import Target

open Finset

-- A test fixes each coordinate to one letter or leaves it free (none).
private abbrev TestLetter := Option (Fin 3)

private def signAt (a : TestLetter) : ℤ := if a = none then -1 else 1

private def meet (b : Finset (Fin 3)) (a : TestLetter) : ℤ :=
  ∑ x : Fin 3, if a = none ∨ a = some x then (if x ∈ b then 1 else 0) else 0

private def miss (t : Fin 3) (a : TestLetter) : ℤ :=
  if a = none ∨ a = some t then 0 else 1

private lemma meet_free (b : Finset (Fin 3)) : meet b none = b.card := by
  simp [meet]

private lemma meet_fixed (b : Finset (Fin 3)) (x : Fin 3) :
    meet b (some x) = if x ∈ b then 1 else 0 := by
  simp [meet]

private lemma local_sums (b : Finset (Fin 3)) (h : b.card = 1 ∨ b.card = 2) :
    (∑ a, meet b a % 2) = 2 ∧
    (∑ a, signAt a * (meet b a % 2)) = (b.card : ℤ) - b.card % 2 := by
  have aux (x : Fin 3) : meet b (some x) % 2 = if x ∈ b then 1 else 0 := by
    rw [meet_fixed]
    split <;> decide
  simp only [Fintype.sum_option, meet_free, aux, signAt, ite_true, reduceCtorEq,
    ite_false, one_mul, neg_one_mul, sum_boole]
  rcases h with h | h <;> norm_num [h]

private lemma factor_sum {j : ℕ} (f : Fin j → TestLetter → ℤ) (r : ℤ)
    (h : ∀ i, ∑ a, f i a = r) :
    (∑ q : Fin j → TestLetter, ∏ i, f i (q i)) = r ^ j := by
  rw [← Fintype.prod_sum f]
  simp [h]

private lemma prod_mod_two {j : ℕ} (f : Fin j → ℤ) :
    (∏ i, f i) % 2 = ∏ i, f i % 2 := by
  suffices ∀ s : Finset (Fin j), (∏ i ∈ s, f i) % 2 = ∏ i ∈ s, f i % 2 from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ← ih, Int.mul_emod]
    have hx : f a % 2 = 0 ∨ f a % 2 = 1 := by omega
    rcases hx with h | h <;> simp [h]

private abbrev Word (j : ℕ) := Fin j → Fin 3
private abbrev Patch (j : ℕ) := Fin j → Finset (Fin 3)
private abbrev Test (j : ℕ) := Fin j → TestLetter

private def pairBox {j : ℕ} (t : Word j) : Patch j := fun i => univ.erase (t i)

private def weight {j : ℕ} (q : Test j) : ℤ := 1 + ∏ i, signAt (q i)

private def volumeIn {j : ℕ} (q : Test j) (b : Patch j) : ℤ :=
  ∏ i, meet (b i) (q i)

private def inside {j : ℕ} (q : Test j) (x : Word j) : ℤ :=
  ∏ i, if q i = none ∨ q i = some (x i) then 1 else 0

private lemma incidence {j : ℕ} (q : Test j) (b : Patch j) :
    volumeIn q b = ∑ x : Word j, inside q x * if ∀ i, x i ∈ b i then 1 else 0 := by
  unfold volumeIn meet
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  simp only [Fintype.prod_ite_zero, inside]
  split <;> simp

private lemma test_size {j : ℕ} (q : Test j) :
    (∑ x : Word j, inside q x) = 3 ^ (univ.filter fun i => q i = none).card := by
  have localSize (i : Fin j) :
      (∑ x : Fin 3, if q i = none ∨ q i = some x then (1 : ℤ) else 0) =
      if q i = none then 3 else 1 := by
    cases h : q i <;> simp
  unfold inside
  rw [← Fintype.prod_sum (fun i x => if q i = none ∨ q i = some x then (1 : ℤ) else 0)]
  simp_rw [localSize]
  rw [← prod_filter, prod_const]

private lemma test_balance {j : ℕ} (q : Test j) (W : Finset (Word j))
    (B : Finset (Patch j))
    (cover : ∀ x : Word j,
      ((W.filter fun t => ∀ i, x i ≠ t i).card = 0 ∧
       (B.filter fun b => ∀ i, x i ∈ b i).card = 1) ∨
      ((W.filter fun t => ∀ i, x i ≠ t i).card = 2 ∧
       (B.filter fun b => ∀ i, x i ∈ b i).card = 0)) :
    (∑ t ∈ W, volumeIn q (pairBox t)) + 2 * (∑ b ∈ B, volumeIn q b) =
      2 * 3 ^ (univ.filter fun i => q i = none).card := by
  simp_rw [incidence]
  rw [sum_comm, sum_comm (s := B), ← test_size, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [pairBox, mem_erase, mem_univ, and_true, ← mul_sum, sum_boole]
  rcases cover x with ⟨h, g⟩ | ⟨h, g⟩ <;> rw [h, g] <;> ring

private lemma has_single {j : ℕ} (W : Finset (Word j)) (B : Finset (Patch j))
    (ne : W.Nonempty)
    (sides : ∀ b ∈ B, ∀ i, (b i).card = 1 ∨ (b i).card = 2)
    (sep : ∀ x : Word j, (W.filter fun t => ∀ i, x i ≠ t i).card = 0 ∨
      (B.filter fun b => ∀ i, x i ∈ b i).card = 0)
    (b : Patch j) (hb : b ∈ B) : ∃ i, (b i).card = 1 := by
  by_contra h
  obtain ⟨t, ht⟩ := ne
  have pick (i : Fin j) : ∃ x ∈ b i, x ≠ t i := by
    have hc := (sides b hb i).resolve_left (fun hi => h ⟨i, hi⟩)
    by_contra hn
    have sub : b i ⊆ {t i} := fun x hx =>
      mem_singleton.mpr (by by_contra he; exact hn ⟨x, hx, he⟩)
    have := card_le_card sub
    rw [card_singleton, hc] at this
    omega
  choose x hx hxt using pick
  rcases sep x with hw | hm
  · exact (card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hxt⟩⟩).ne' hw
  · exact (card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hx⟩⟩).ne' hm

private lemma weight_sum (j : ℕ) :
    (∑ q : Test j, weight q) = 4 ^ j + 2 ^ j := by
  unfold weight
  rw [sum_add_distrib, factor_sum (fun _ : Fin j => signAt) 2
    (by intro i; simp [Fintype.sum_option, signAt])]
  simp [Test, TestLetter]

private lemma word_sum {j : ℕ} (t : Word j) :
    (∑ q : Test j, ∏ i, miss (t i) (q i)) = 2 ^ j := by
  apply factor_sum (fun i => miss (t i))
  have h : ∀ a : Fin 3, (∑ x : TestLetter, miss a x) = 2 := by decide
  exact fun i => h (t i)

private lemma patch_sum {j : ℕ} (b : Patch j)
    (sides : ∀ i, (b i).card = 1 ∨ (b i).card = 2)
    (one : ∃ i, (b i).card = 1) :
    (∑ q : Test j, weight q * (volumeIn q b % 2)) = 2 ^ j := by
  obtain ⟨k, hk⟩ := one
  simp only [weight, volumeIn, prod_mod_two, add_mul, one_mul, ← prod_mul_distrib]
  rw [sum_add_distrib, factor_sum (fun i a => meet (b i) a % 2) 2
    (fun i => (local_sums _ (sides i)).1)]
  rw [← Fintype.prod_sum (fun i a => signAt a * (meet (b i) a % 2))]
  have h := (local_sums (b k) (sides k)).2
  rw [hk] at h
  rw [prod_eq_zero (mem_univ k) (show (∑ a, signAt a * (meet (b k) a % 2)) = 0 by
    rw [h]; decide), add_zero]

private lemma pair_meet (t : Fin 3) (a : TestLetter) :
    meet (univ.erase t) a =
      (if a = none then 2 else 1) * (if a = some t then 0 else 1) := by
  cases a with
  | none => simp [meet_free, card_erase_of_mem]
  | some x =>
    by_cases h : x = t <;> simp [meet_fixed, h]

private lemma pair_volume {j : ℕ} (q : Test j) (t : Word j) :
    volumeIn q (pairBox t) = 2 ^ (univ.filter fun i => q i = none).card *
      ∏ i, (if q i = some (t i) then 0 else 1) := by
  simp only [volumeIn, pairBox, pair_meet, prod_mul_distrib]
  rw [← prod_filter, prod_const]

-- With two or more free coordinates each skeleton intersection is divisible
-- by four. The balance equation then forces an odd patch intersection.
private lemma test_bound {j : ℕ} (q : Test j) (W : Finset (Word j)) (B : Finset (Patch j))
    (balance : (∑ t ∈ W, volumeIn q (pairBox t)) + 2 * (∑ b ∈ B, volumeIn q b) =
      2 * 3 ^ (univ.filter fun i => q i = none).card) :
    weight q ≤ (∑ t ∈ W, ∏ i, miss (t i) (q i)) +
      ∑ b ∈ B, weight q * (volumeIn q b % 2) := by
  let r := (univ.filter fun i => q i = none).card
  have form : weight q = 1 + (-1) ^ r := by
    unfold weight signAt
    rw [← prod_filter, prod_const]
  have nonneg : 0 ≤ ∑ t ∈ W, ∏ i, miss (t i) (q i) := by
    apply sum_nonneg
    intro t _
    apply prod_nonneg
    intro i _
    unfold miss
    split <;> decide
  have rem : 0 ≤ ∑ b ∈ B, volumeIn q b % 2 :=
    sum_nonneg fun _ _ => Int.emod_nonneg _ (by decide)
  rw [← mul_sum]
  by_cases hw : weight q = 0
  · rw [hw, zero_mul, add_zero]
    exact nonneg
  have two : weight q = 2 := by
    rcases neg_one_pow_eq_or ℤ r with h | h <;> omega
  rw [two]
  by_cases hpos : 0 < ∑ b ∈ B, volumeIn q b % 2
  · omega
  have evenB : (2 : ℤ) ∣ ∑ b ∈ B, volumeIn q b := by
    have he := le_antisymm (le_of_not_gt hpos) rem
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun b (_ : b ∈ B) => Int.emod_nonneg (volumeIn q b) (by decide : (2 : ℤ) ≠ 0))).mp he
    exact dvd_sum fun b hb => Int.dvd_of_emod_eq_zero (hz b hb)
  change _ = 2 * 3 ^ r at balance
  by_cases hr : r = 0
  · have fixed (i : Fin j) : q i ≠ none := by
      intro hi
      have : 0 < r := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      omega
    have hs (t : Word j) : volumeIn q (pairBox t) = ∏ i, miss (t i) (q i) := by
      rw [pair_volume, show (univ.filter fun i => q i = none).card = 0 from hr,
        pow_zero, one_mul]
      exact prod_congr rfl fun i _ => by simp [miss, fixed i]
    have hb : 0 ≤ ∑ b ∈ B, volumeIn q b := by
      apply sum_nonneg
      intro b _
      apply prod_nonneg
      intro i _
      unfold meet
      apply sum_nonneg
      intro x _
      split_ifs <;> decide
    simp_rw [hs, hr, pow_zero] at balance
    omega
  have hr2 : 2 ≤ r := by
    by_contra h
    have : r = 1 := by omega
    rw [this, pow_one] at form
    omega
  have four : (4 : ℤ) ∣ ∑ t ∈ W, volumeIn q (pairBox t) := by
    apply dvd_sum
    intro t _
    rw [pair_volume]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hr2) _
  have odd : Odd ((3 : ℤ) ^ r) := Odd.pow (by decide : Odd (3 : ℤ))
  obtain ⟨z, hz⟩ := odd
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨j, W, B, ne, sides, cover, total⟩
  have single := has_single W B ne sides (fun x =>
    (cover x).imp And.left And.right)
  have bound := sum_le_sum (s := (univ : Finset (Test j)))
    (fun q _ => test_bound q W B (test_balance q W B cover))
  rw [weight_sum, sum_add_distrib, sum_comm, sum_comm (t := B)] at bound
  have hp (b : Patch j) (hb : b ∈ B) := patch_sum b (sides b hb) (single b hb)
  rw [sum_congr (s₂ := B) rfl hp] at bound
  simp_rw [word_sum] at bound
  simp only [sum_const, nsmul_eq_mul, ← add_mul, ← Nat.cast_add, total,
    Nat.cast_pow, Nat.cast_ofNat] at bound
  have h : (2 : ℤ) ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
  rw [h] at bound
  have : (0 : ℤ) < 2 ^ j := by positivity
  omega
