-- Prove2me | Theorems.hex_0e.hex_62.Thm_QBehNSA_proposition_S2
-- name    : QBehNSA.proposition_S2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:44.438569+00:00
-- url     : https://prove2.me/theorems/0e62d681-4cc7-5c6e-88ba-e023a9cb0c37
-- title:
--   Proposition S2 — four projections with $\sum P_i=\alpha I$, $1<\alpha<2$, force $\alpha=2-2/m$, $m\ge3$
-- statement:
--   If four orthogonal projections $P_1,\dots,P_4$ on a nonzero complex Hilbert space (of any dimension, not necessarily separable; the projections need not commute) satisfy $\sum_{i=1}^4P_i=\alpha I$ with $1<\alpha<2$, then $\alpha=2-2/m$ for an integer $m\ge3$.
--
--   Differences from the source: none.
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Proposition S2, p. 6

import Mathlib

namespace QBehNSA

/-- **Proposition S2 (A dimension-independent restriction).** arXiv:2609.18865v1,
Proposition S2, p. 6. If four orthogonal projections `P₁, …, P₄` on a nonzero complex Hilbert
space (any dimension, not necessarily separable; the projections need not commute) satisfy
`Σᵢ Pᵢ = α I` with `1 < α < 2`, then `α = 2 − 2/m` for an integer `m ≥ 3`. -/
theorem proposition_S2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (P : Fin 4 → H →L[ℂ] H) (hP : ∀ i, IsStarProjection (P i))
    (α : ℝ) (h1 : 1 < α) (h2 : α < 2) (hsum : ∑ i, P i = (α : ℂ) • (1 : H →L[ℂ] H)) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by sorry

end QBehNSA
