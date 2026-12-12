import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (j : ℕ) (words : Finset (Fin j → Fin 3))
    (masks : Finset (Fin j → Finset (Fin 3))),
    let skeletonCount := fun x : Fin j → Fin 3 =>
      (words.filter (fun t => ∀ i : Fin j, x i ≠ t i)).card
    let maskCount := fun x : Fin j → Fin 3 =>
      (masks.filter (fun box => ∀ i : Fin j, x i ∈ box i)).card
    words.Nonempty ∧
      (∀ box ∈ masks, ∀ i : Fin j, (box i).card = 1 ∨ (box i).card = 2) ∧
      (∀ x : Fin j → Fin 3,
        (skeletonCount x = 0 ∧ maskCount x = 1) ∨
        (skeletonCount x = 2 ∧ maskCount x = 0)) ∧
      words.card + masks.card = 2 ^ j
