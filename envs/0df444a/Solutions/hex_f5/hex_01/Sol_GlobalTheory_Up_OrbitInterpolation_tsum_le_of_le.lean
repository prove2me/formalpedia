-- Prove2me | solution 1 for GlobalTheory.Up.OrbitInterpolation.tsum_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:25.495244+00:00
-- url     : https://prove2.me/submissions/539aa352-9a60-4a93-b132-c45f578de102

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_78.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DminCptEq
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_a5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLeNormDev
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KaFrameOfDelta
import Definitions.hex_aa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnOfCharts
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFSublevelLtTop
import Definitions.hex_9e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumRangeBlocks
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.OrbitInterpolation
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.Up.OrbitInterpolation
theorem _root_.solution {ι : Type} {f s : ι → ℝ} (hf : Summable f) (hf0 : ∀ i, 0 ≤ f i) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ i, f i ≤ η * s i) {C : ℝ≥0∞} (hC : C < ⊤) (hs : ∑' i, ENNReal.ofReal (s i) ≤ C) :
    ∑' i, f i ≤ η * C.toReal := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_tsum_of_nonneg hf0 hf,
    ENNReal.ofReal_mul hη, ENNReal.ofReal_toReal hC.ne]
  refine le_trans (ENNReal.tsum_le_tsum fun i => ?_)
    (ENNReal.tsum_mul_left.le.trans (mul_le_mul_right hs _))
  rw [← ENNReal.ofReal_mul hη]
  exact ENNReal.ofReal_le_ofReal (h i)
end GlobalTheory.Up.OrbitInterpolation
