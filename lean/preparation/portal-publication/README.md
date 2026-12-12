# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can a Ternary Skeleton Construction Meet the Partition Threshold?

## Original statement

    Does there exist a dimension $j$ and a skeleton construction with $S$ all-pair boxes and $c$ patch boxes for which $S+c=2^j$? A positive answer should exhibit the skeleton words and a partition of the uncovered points. A negative answer should rule out this equality in every dimension under the stated conditions.

## Source or original work

    Patrick White, New Bounds for Double Covers of the Discrete Box, arXiv preprint, 2026. The skeleton construction is defined at the start of Section Eight and the question is posed in Remark Eight dot Three.

## Definitions and assumptions

    Let $[3]=\{0,1,2\}$ and $j\in\mathbb{N}$. The skeleton is a nonempty set of words $T\subseteq [3]^j$, with $S=|T|$. Each $t\in T$ determines the box $A_t=\prod_{i=1}^j([3]\setminus\{t_i\})$, whose coordinate sides all have size two. For every $x\in[3]^j$, the number $N(x)=|\{t\in T:x\in A_t\}|$ must be either zero or two. The $c$ patch boxes partition the hole set $H=\{x\in[3]^j:N(x)=0\}$. Each patch box is a product of nonempty proper subsets of $[3]$, one per coordinate. Thus every point of $H$ belongs to exactly one patch box, and every point with $N(x)=2$ belongs to zero patch boxes. The skeleton is required to be nonempty because the lift coefficient in the remark would otherwise be undefined at the proposed equality.
