-- Prove2me | Theorems.hex_40.hex_1a.Thm_GlobalTheory_MinorRatioNear_sgnMat_map_conj
-- name    : GlobalTheory.MinorRatioNear.sgnMat_map_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:33:18.207434+00:00
-- url     : https://prove2.me/theorems/401a0cc3-1b29-51c4-8968-58be34355d3c
-- title:
--   Minor Ratio Near: sgn Mat map conj
-- statement:
--   The Minor Ratio Near construction uses the sgn Mat map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MulSgnMatMulConjTranspose.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MulSgnMatMulConjTranspose.lean#L23-L25

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
  MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.MinorRatioNear

theorem GlobalTheory.MinorRatioNear.sgnMat_map_conj (r p : ℕ) : (sgnMat r p).map (starRingEnd ℂ) = sgnMat r p := by sorry
