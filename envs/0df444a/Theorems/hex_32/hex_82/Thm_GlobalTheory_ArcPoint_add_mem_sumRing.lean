-- Prove2me | Theorems.hex_32.hex_82.Thm_GlobalTheory_ArcPoint_add_mem_sumRing
-- name    : GlobalTheory.ArcPoint.add_mem_sumRing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:18:24.705688+00:00
-- url     : https://prove2.me/theorems/3282f8f7-6113-40fb-917d-40c136c7f61f
-- title:
--   Arc Point: add mem sum Ring
-- statement:
--   The Arc Point construction uses the add mem sum Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ChartCoordinatesHasSum.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ChartCoordinatesHasSum.lean#L41-L44

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Conv GlobalTheory.Points
open scoped LaurentSeries PowerSeries

theorem GlobalTheory.ArcPoint.add_mem_sumRing {w : ℂ} {s t : ℂ⸨X⸩} {x y : ℂ} (h : (s, x) ∈ sumRing w)
    (h' : (t, y) ∈ sumRing w) : (s + t, x + y) ∈ sumRing w := by sorry
