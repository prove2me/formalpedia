-- Prove2me | Theorems.hex_41.hex_43.Thm_CumulantFermion_proposition_2
-- name    : CumulantFermion.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:06.977036+00:00
-- url     : https://prove2.me/theorems/41433dce-1926-5746-8760-84f527c60582
-- title:
--   Proposition 2 (corrected: $t\in[0,1]^{n-1}$) — Gram representation $a_\omega(t)_{jk}=\langle u_j,u_k\rangle$ with unit vectors $u_j\in\mathbb R^n$
-- statement:
--   For a nested sequence $X_1\subset\cdots\subset X_{n-1}$ of subsets of an $n$-element vertex set with $|X_i|=i$ and every $t\in[0,1]^{n-1}$, there are unit vectors $u_1,\dots,u_n\in\mathbb R^n$ with $a_\omega(t)_{jk}=\langle u_j,u_k\rangle$ for all $j,k$.
--
--   Differences from the source:
--   - correction: t ∈ ℝ^{n−1} → t ∈ [0,1]^{n−1}; reason: false as printed: n = 2, t_1 = 2 gives a_ω(t)_{12} = 2, not an inner product of unit vectors; a_ω is defined on [0,1]^{n−1} (Eq. (44), p. 36) and the proof uses √(1 − t_ℓ²)
--   - encoding: a chain X_1 ⊂ ⋯ ⊂ X_{n−1} ⊂ N with |X_i| = i → the prefix sets X_i = {ω(1), …, ω(i)} of an ordering ω of Fin n; reason: every such chain is the prefix chain of an ordering, and a_ω depends only on the chain
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Proposition 2, p. 39

import Definitions.hex_41.hex_53.Def_CumulantFermion_Tree

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Proposition 2**, with the source's domain `t ∈ [0,1]^{n−1}` of `a_ω` (Eq. (44)). For a nested sequence
`X_1 ⊂ ⋯ ⊂ X_{n−1}` with `|X_i| = i` (the prefix sets of an ordering `ω` of `Fin n`) and every
`t ∈ [0,1]^{n−1}`, there are unit vectors `u_1, …, u_n ∈ ℝ^n` with `a_ω(t)_{jk} = ⟨u_j, u_k⟩` for all
`j, k`. As printed (`t ∈ ℝ^{n−1}`) it is false (`n = 2`, `t_1 = 2`)
(arXiv:2512.12010v2, Proposition 2, p. 39; Eq. (44), p. 36). -/
theorem proposition_2 (n : ℕ) (hn : 1 ≤ n) (ω : Equiv.Perm (Fin n)) (t : Fin (n - 1) → ℝ)
    (ht : t ∈ Set.Icc (0 : Fin (n - 1) → ℝ) 1) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ j, ‖u j‖ = 1) ∧ ∀ j k, aW ω t j k = inner ℝ (u j) (u k) := by sorry

end CumulantFermion
