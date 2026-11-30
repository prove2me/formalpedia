-- Prove2me | solution 1 for Malliavin.inner_timeDerivativeOfFirstChaos_tensorLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:01:52.122737+00:00
-- url     : https://prove2.me/submissions/accfbcdb-7216-47a0-93b2-9addafb2981e

import Definitions.hex_ff.hex_5c.Def_Malliavin_WienerIntegral
import Definitions.hex_c8.hex_96.Def_Malliavin_FubiniLift
import Definitions.hex_5f.hex_10.Def_Malliavin_MalliavinDerivative
import Mathlib.Tactic.Recall
import Definitions.hex_2f.hex_23.Def_Malliavin_TimeDerivative
import Theorems.hex_ff.hex_cf.Thm_Malliavin_inner_wienerIntegralEquiv_symm
import Theorems.hex_35.hex_e4.Thm_Malliavin_timeDerivativeOfFirstChaos_apply
import Theorems.hex_a8.hex_9b.Thm_Malliavin_inner_fubiniLift_tensorLp


set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
open Malliavin
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} [SFinite P]
namespace Malliavin
theorem _root_.solution (hB : IsPreBrownianReal B P)
    (U : Lp (firstChaos hB) 2 P) (A : FiniteMeasurableSet P)
    (g : Lp ℝ 2 nonnegativeLebesgueMeasure) :
    ⟪timeDerivativeOfFirstChaos hB U, tensorLp A g⟫_ℝ =
      ∫ ω in A.1, ⟪wienerIntegral hB g, (U ω : RandomL2 P)⟫_ℝ ∂P := by
  rw [timeDerivativeOfFirstChaos_apply, inner_fubiniLift_tensorLp]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    (coeFn_compLpₗᵢ (wienerIntegralEquiv hB).symm.toLinearIsometry U)] with ω hω
  rw [hω, LinearIsometryEquiv.coe_toLinearIsometry, inner_wienerIntegralEquiv_symm]
end Malliavin
