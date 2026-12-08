-- Prove2me | Theorems.hex_34.hex_c3.Thm_HarrowNielsenRobust_eq_51
-- name    : HarrowNielsenRobust.eq_51
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:21.936393+00:00
-- url     : https://prove2.me/theorems/34c37e42-ed23-5719-b972-5844a5e41249
-- title:
--   Eq. (51) — $R(\mathcal E\|\mathcal F)=R^{R_AA:BR_B}(\rho(\mathcal E)\|\rho(\mathcal F))$
-- statement:
--   For trace-preserving quantum operations $\mathcal E,\mathcal F$ on $A\otimes B$, $R(\mathcal E\|\mathcal F)=R^{R_AA:BR_B}(\rho(\mathcal E)\|\rho(\mathcal F))$ (both $+\infty$ when no $t$ works).
--
--   Differences from the source:
--   - encoding: ρ(E) on R_A A B R_B, cut R_A A : B R_B (Eq. (5)) → choi E indexed by ((r,x),(y,s)) ∈ (a×a)×(b×b); the cut is the outer product; reason: same operator, reordered tensor factors
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Eq. (51), p. 9

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Eq. (51), arXiv:quant-ph/0301108v1, p. 9. For trace-preserving quantum operations `E`, `F` on
`A ⊗ B`, `R(E‖F) = R^{R_A A : B R_B}(ρ(E)‖ρ(F))`. -/
theorem eq_51 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E F : MatrixMap (a × b) (a × b) ℂ) (hE : IsChannel E) (hF : IsChannel F) :
    relRob E F = relRobState (choi E) (choi F) := by sorry

end HarrowNielsenRobust
