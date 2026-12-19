-- Prove2me | solution 1 for CVQKD.Discrete.residual_lower
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:45.968038+00:00
-- url     : https://prove2.me/submissions/57de41a5-ba62-4a17-a99f-f4e3e42a7e43

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
import Definitions.hex_46.hex_f1.Def_CVQKD_Discrete_Correction_Residual
import Definitions.hex_e8.hex_2f.Def_CVQKD_Discrete_Correction_Shift
import Definitions.hex_47.hex_61.Def_CVQKD_Discrete_Correction_Slope
import Definitions.hex_65.hex_34.Def_CVQKD_Discrete_Covariance_Determinant
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_31.hex_0b.Def_CVQKD_Discrete_Covariance_Warm
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_35.hex_6e.Thm_CVQKD_Discrete_combined_raised
import Theorems.hex_ea.hex_f9.Thm_CVQKD_Discrete_conditional_identity
import Theorems.hex_7a.hex_0c.Thm_CVQKD_Discrete_physical_shift
import Theorems.hex_fd.hex_f6.Thm_CVQKD_Discrete_shifted_residual

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem solution {c x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hc : 0 ≤ c) (hca : SlopeTest (unconditionalFirstRatio Λ) x c)
    (hcb : SlopeTest (unconditionalSecondRatio Λ) x c) :
    let t := conditionalRatio Λ
    1/(1-t) + c*t/(1-t)^2 ≤ warmResidual Λ x := by
  have ha := unconditionalFirstRatio_nonneg Λ hΛ
  have ha' := unconditionalFirstRatio_lt_one Λ hΛ
  have hb := unconditionalSecondRatio_nonneg Λ hΛ
  have hb' := unconditionalSecondRatio_lt_one Λ hΛ
  have hw := unconditionalSqueezing_norm_lt_one Λ hΛ
  have hg := squeezedThermalGap_pos ha ha' hb hb' hw
  have hD := modeGap_pos ha ha' hb' (sq_nonneg ‖unconditionalSqueezing Λ‖)
  have hu : 0 ≤ 1-‖unconditionalSqueezing Λ‖^2 := by
    nlinarith [norm_nonneg (unconditionalSqueezing Λ)]
  dsimp only [warmResidual,warmFirst,warmSecond]
  rw [(physical_shift hΛ).1,(physical_shift hΛ).2,shifted_residual ha ha' hb' hw x,
    conditional_identity (show 0 < 1 - unconditionalFirstRatio Λ * unconditionalSecondRatio Λ *
      ‖unconditionalSqueezing Λ‖^2 from hg) hD]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (combined_raised ha ha' hb hb' (sq_nonneg _) hx hx' hc hca hcb)
      hu) (sq_nonneg _))
