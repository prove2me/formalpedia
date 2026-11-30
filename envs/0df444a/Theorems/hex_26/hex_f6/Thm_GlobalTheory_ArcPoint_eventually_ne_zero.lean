-- Prove2me | Theorems.hex_26.hex_f6.Thm_GlobalTheory_ArcPoint_eventually_ne_zero
-- name    : GlobalTheory.ArcPoint.eventually_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:13:54.021913+00:00
-- url     : https://prove2.me/theorems/26f6e827-c8ad-5f4f-a220-357a8388d1ba
-- title:
--   Arc Point: eventually ne zero
-- statement:
--   The Arc Point construction uses the eventually ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ChartCoordinatesHasSum.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ChartCoordinatesHasSum.lean#L64-L68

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

theorem GlobalTheory.ArcPoint.eventually_ne_zero {s : ℂ⸨X⸩} {v : ℂ → ℂ}
    (h : ∀ᶠ w in upI, (s, v w) ∈ sumRing w) (h0 : s ≠ 0) : ∀ᶠ w in upI, v w ≠ 0 := by sorry
