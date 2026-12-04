-- Prove2me | solution 1 for L0BnB.Relax.VPRinf_le_VB
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:32:12.794274+00:00
-- url     : https://prove2.me/submissions/f39c7cfb-ea7e-4ca5-9d10-5752ad6a130c

import Mathlib
import Definitions.hex_db.hex_0c.Def_L0BnB_Relax_VB
import Definitions.hex_a2.hex_c8.Def_L0BnB_Relax_VPRinf
import Theorems.hex_a5.hex_70.Thm_L0BnB_Relax_bigM_vs_perspective_relaxation
namespace L0BnB.Relax

/-- **Eq. (10): `V_B(M) ≥ V_PR(∞)` if `M ≤ ½√(λ₀/λ₂)`.**
Hazimeh, Mazumder, Saab, *Sparse Regression at Scale: Branch-and-Bound rooted in First-Order
Optimization*, arXiv:2004.06152v2, Proposition 2, eq. (10), p. 7: "`V_B(M) ≥ V_PR(∞)`, if `M ≤ (1/2)√(λ0/λ2)`"; p. 8: "the
result of Proposition 2 applies for any `M ≥ 0`, even if it is mis-specified." Proof: (40), p. 29.

For every `X, y`, `λ₀, λ₂ > 0` and `0 ≤ M ≤ ½√(λ₀/λ₂)`, the value of the interval relaxation of
PR(∞) is at most that of the interval relaxation of B(M).

**Formalization Note.** `M = 0` is included and no hypothesis ties `M` to an optimal solution of
(1) (paper.md Reading 2). -/
theorem _root_.solution {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam0 lam2 M : ℝ) (h0 : 0 < lam0) (h2 : 0 < lam2) (hM : 0 ≤ M)
    (hM2 : M ≤ 1 / 2 * Real.sqrt (lam0 / lam2)) :
    VPRinf X y lam0 lam2 ≤ VB X y lam0 lam2 M := by
  first
  | exact (((L0BnB.Relax.bigM_vs_perspective_relaxation X y lam0 lam2 M h0 h2 hM)).1 hM2)
  | (intros; exact (((L0BnB.Relax.bigM_vs_perspective_relaxation X y lam0 lam2 M h0 h2 hM)).1 hM2))
  | (apply L0BnB.Relax.bigM_vs_perspective_relaxation <;> first | assumption | infer_instance)

end L0BnB.Relax
