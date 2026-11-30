-- Prove2me | solution 1 for GlobalTheory.ArcPoint.mem_convLaurent_of_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:25:40.09024+00:00
-- url     : https://prove2.me/submissions/bd3a11b8-2fc7-4f5d-b138-550789a31155

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum
import Theorems.hex_76.hex_1f.Thm_GlobalTheory_ArcPoint_eventually_upI
import Theorems.hex_c3.hex_40.Thm_GlobalTheory_ArcPoint_mem_sumRing
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_Conv_mem_convLaurent_iff_halfRing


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
namespace GlobalTheory.ArcPoint
theorem _root_.solution {s : ℂ⸨X⸩} {v : ℂ → ℂ}
    (h : ∀ᶠ w in upI, (s, v w) ∈ sumRing w) : s ∈ convLaurent := by
  obtain ⟨T, hT⟩ := eventually_upI.1 h
  exact mem_convLaurent_iff_halfRing.2 ⟨T, fun w hw => (mem_sumRing.1 (hT w hw)).summable⟩
end GlobalTheory.ArcPoint
