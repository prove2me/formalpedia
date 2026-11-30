-- Prove2me | solution 1 for GlobalTheory.ArcPoint.eventually_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:45:39.768978+00:00
-- url     : https://prove2.me/submissions/56e9cbf7-e757-4243-80d5-985448ec65a8

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum
import Theorems.hex_76.hex_1f.Thm_GlobalTheory_ArcPoint_eventually_upI
import Theorems.hex_c3.hex_40.Thm_GlobalTheory_ArcPoint_mem_sumRing
import Theorems.hex_fb.hex_74.Thm_GlobalTheory_ArcPoint_mul_mem_sumRing
import Theorems.hex_d4.hex_eb.Thm_GlobalTheory_ArcPoint_mem_convLaurent_of_eventually
import Theorems.hex_26.hex_f6.Thm_GlobalTheory_ArcPoint_eventually_ne_zero
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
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
theorem _root_.solution {s t : ℂ⸨X⸩} {v u : ℂ → ℂ}
    (hst : ∀ᶠ w in upI, (s * t, v w * u w) ∈ sumRing w) (ht : ∀ᶠ w in upI, (t, u w) ∈ sumRing w)
    (h0 : t ≠ 0) : ∀ᶠ w in upI, (s, v w) ∈ sumRing w := by
  have hs : s ∈ convLaurent := by
    have := mul_mem (mem_convLaurent_of_eventually hst)
      (convLaurent.inv_mem (mem_convLaurent_of_eventually ht))
    rwa [mul_inv_cancel_right₀ h0] at this
  obtain ⟨T, hT⟩ := mem_convLaurent_iff_halfRing.1 hs
  filter_upwards [hst, ht, eventually_ne_zero ht h0, eventually_upI.2 ⟨T, hT⟩] with w h1 h2 h3 h4
  have h5 : (s, lsum s (eTwoPi w)) ∈ sumRing w := h4.hasSum
  have h6 := (mem_sumRing.1 (mul_mem_sumRing h5 h2)).unique (mem_sumRing.1 h1)
  rwa [mul_right_cancel₀ h3 h6] at h5
end GlobalTheory.ArcPoint
