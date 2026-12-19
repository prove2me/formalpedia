-- Prove2me | solution 1 for CVQKD.Operator.integrable_diagonal_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:59.606933+00:00
-- url     : https://prove2.me/submissions/63394a45-4e0f-446c-b078-aee463ce05c6

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory
open CVQKD
open CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H]

theorem solution {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u : H) :
    Integrable (fun x => ‖inner ℂ u (ψ x)‖ ^ 2) μ := by
  have h := (((ContinuousLinearMap.apply ℂ H u).integrable_comp hi).const_inner (𝕜 := ℂ) u).re
  convert h using 1
  funext x
  dsimp
  rw [inner_smul_right,
    ← inner_conj_symm (ψ x) u, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
