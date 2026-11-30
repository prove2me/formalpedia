-- Prove2me | Theorems.hex_00.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_shortSeriesRamifiedPlaceTwo_of_charts
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.shortSeriesRamifiedPlaceTwo_of_charts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:37:17.45036+00:00
-- url     : https://prove2.me/theorems/0044bce3-2fab-5857-9697-cf6d7d3a0d2f
-- title:
--   Pullback Sections: short Series Ramified Place Two of charts
-- statement:
--   The Pullback Sections construction uses the short Series Ramified Place Two of charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L319-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L319-L325

import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.shortSeriesRamifiedPlaceTwo_of_charts (hN : ShortFreeNSt) (hV : ShortValChartSt) (hCR : ChartValueRamifiedAnyLevel) {D : D7}
    (hOff : PdOffRamD D) : ShortSeriesRamifiedPlaceTwoAt D := by sorry
