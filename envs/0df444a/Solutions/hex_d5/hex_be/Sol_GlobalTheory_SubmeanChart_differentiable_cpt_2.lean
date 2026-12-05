-- Prove2me | solution 2 for GlobalTheory.SubmeanChart.differentiable_cpt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:01:27.908571+00:00
-- url     : https://prove2.me/submissions/9cd913f8-8f98-470f-ab40-235c6fc8bc16

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EnormPowLeInvMeasureMulLintegralBall
import Definitions.hex_fa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChartStatement
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_fd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMeanValueFlagChartInvariantMeasure
import Theorems.hex_f6.hex_b7.Thm_GlobalTheory_MeasInv_differentiable_cpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SubmeanChart
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem _root_.solution (X : Data E r) (x0 : Frame X.Ψ r) : Differentiable ℂ (cpt X x0) := by
  first
  | exact (GlobalTheory.MeasInv.differentiable_cpt x0)
  | (intros; exact (GlobalTheory.MeasInv.differentiable_cpt x0))
  | (apply GlobalTheory.MeasInv.differentiable_cpt <;> first | assumption | infer_instance)
