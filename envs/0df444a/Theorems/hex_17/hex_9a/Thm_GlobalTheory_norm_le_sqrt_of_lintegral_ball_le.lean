-- Prove2me | Theorems.hex_17.hex_9a.Thm_GlobalTheory_norm_le_sqrt_of_lintegral_ball_le
-- name    : GlobalTheory.norm_le_sqrt_of_lintegral_ball_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:37:34.774556+00:00
-- url     : https://prove2.me/theorems/179add80-ce25-5f07-9083-00ba5b5e9310
-- title:
--   Global Theory: norm le sqrt of lintegral ball le
-- statement:
--   The Global Theory construction uses the norm le sqrt of lintegral ball le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/NormLeSqrtWeightNearOrthonormal.lean#L14-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/NormLeSqrtWeightNearOrthonormal.lean#L14-L40

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_7f.hex_89.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MeasurableEmbeddingRotAbout
import Definitions.hex_d4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeSqrtWeightNearOrthonormal
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory

theorem GlobalTheory.norm_le_sqrt_of_lintegral_ball_le (n : ℕ) (z : V n) {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a)
    (u : V n → ℂ) (hu : DifferentiableOn ℂ u (Metric.ball z R)) {I : ℝ≥0∞} (hI : I < ⊤)
    (h : ∫⁻ w in Metric.ball z R, ENNReal.ofReal (‖u w‖ ^ 2) ≤ ENNReal.ofReal a * I) :
    ‖u z‖ ≤ Real.sqrt (I.toReal / (volume (Metric.ball (0 : V n) R)).toReal) * Real.sqrt a := by sorry
