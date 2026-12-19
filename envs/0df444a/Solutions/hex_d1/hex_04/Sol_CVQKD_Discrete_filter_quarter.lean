-- Prove2me | solution 1 for CVQKD.Discrete.filter_quarter
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:09:21.017487+00:00
-- url     : https://prove2.me/submissions/792d264d-7de6-4831-8684-edb837c35a62

import Definitions.hex_52.hex_97.Def_CVQKD_Discrete_Protocol_Sylvester
import Definitions.hex_15.hex_d6.Def_CVQKD_Discrete_Protocol_Variational

noncomputable section

/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
open CVQKD
open CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]

theorem solution (S : H →L[ℂ] H) (hS : S.IsPositive)
    (A : G →L[ℂ] H) (V : H →L[ℂ] G) {δ : ℝ} (hδ : 0 < δ)
    (he : FilterEquation S A V δ) :
    (adjoint V).comp V ≤ (1/4:ℝ) • S := by
  rw [ContinuousLinearMap.le_def,isPositive_iff_complex]
  intro x
  have hp := (isPositive_iff_complex S).mp hS x
  have hv := filter_quarter_form S hS A V hδ he x
  change (↑(inner ℂ (S x) x).re : ℂ) = _ ∧ _ at hp
  have hi : inner ℂ (V x) (V x) = ((‖V x‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  change ↑(inner ℂ (((((1/4:ℝ) : ℂ)) • S x) - adjoint V (V x)) x).re =
    inner ℂ (((((1/4:ℝ) : ℂ)) • S x) - adjoint V (V x)) x ∧
      0 ≤ (inner ℂ (((((1/4:ℝ) : ℂ)) • S x) - adjoint V (V x)) x).re
  simp only [inner_sub_left,inner_smul_left,Complex.conj_ofReal,adjoint_inner_left,
    hi,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re]
  constructor
  · rw [Complex.ofReal_sub,Complex.ofReal_mul,hp.1]
  · linarith
