-- Prove2me | Theorems.hex_11.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_shortPlaceBqd_at
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.shortPlaceBqd_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:37:19.978696+00:00
-- url     : https://prove2.me/theorems/11ecef29-8b97-53e4-9132-c49eb6081626
-- title:
--   Pullback Sections: short Place Bqd at
-- statement:
--   The Pullback Sections construction uses the short Place Bqd at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L327-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L327-L347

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.shortPlaceBqd_at (hN : ShortFreeNSt) (hV : ShortValChartSt) (hCR : ChartValueRamifiedAnyLevel) {D : D7}
    (hOff : PdOffRamD D) : ShortPlaceBqdAt D := by sorry
