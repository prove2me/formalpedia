-- Prove2me | Theorems.hex_2b.hex_73.Thm_GlobalTheory_FlatPoints_norm_comb_sq_le
-- name    : GlobalTheory.FlatPoints.norm_comb_sq_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:10:20.28997+00:00
-- url     : https://prove2.me/theorems/2b7310f9-0940-550b-a82a-6db2178f4778
-- title:
--   Flat Points: norm comb sq le
-- statement:
--   The Flat Points construction uses the norm comb sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SumNormSqOrbit.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SumNormSqOrbit.lean#L16-L20

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_c5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfLeSumPnormSq
import Definitions.hex_ee.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EventuallySplit
import Definitions.hex_fe.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumNormSqOrbit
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
open GlobalTheory GlobalTheory.FlatPoints
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.FlatPoints.norm_comb_sq_le {N : ℕ} (t a : Fin N → ℂ) :
    ‖∑ j, t j * a j‖ ^ 2 ≤ (∑ j, ‖t j‖ ^ 2) * ∑ j, ‖a j‖ ^ 2 := by sorry
