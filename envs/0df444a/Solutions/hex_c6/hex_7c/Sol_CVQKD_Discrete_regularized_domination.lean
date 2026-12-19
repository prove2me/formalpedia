-- Prove2me | solution 1 for CVQKD.Discrete.regularized_domination
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:12:25.799596+00:00
-- url     : https://prove2.me/submissions/c46b1516-65eb-4941-adf0-de1fa33a565b

import Definitions.hex_a4.hex_98.Def_CVQKD_Discrete_Protocol_Regularized
import Definitions.hex_52.hex_97.Def_CVQKD_Discrete_Protocol_Sylvester
import Theorems.hex_d1.hex_04.Thm_CVQKD_Discrete_filter_quarter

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
open scoped NNReal

theorem solution {S : H →L[ℂ] H} (hS : S.IsPositive)
    (A : G →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) :
    let V := regularizedAdjoint hS A hδ
    (adjoint V).comp V ≤ (1/4:ℝ) • S :=
  filter_quarter S hS A _ hδ (regularized_equation hS A hδ)
