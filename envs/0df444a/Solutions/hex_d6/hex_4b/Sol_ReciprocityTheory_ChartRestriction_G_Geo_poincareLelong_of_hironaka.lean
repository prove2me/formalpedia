-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.poincareLelong_of_hironaka
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:58.580432+00:00
-- url     : https://prove2.me/submissions/9d5ead08-d702-4460-a657-ff71cf09d2a0

import Definitions.hex_76.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterResExists
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_e4.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedZ
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
import Theorems.hex_99.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resExists_of_hironaka
import Theorems.hex_05.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_poincareLelong_of_resolution_pushforward
import Theorems.hex_ca.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resBridge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
variable (h : ReciprocityTheory.AnForm.R.FinalTheorems.GFLogStC ∧ ReciprocityTheory.AnForm.R.FinalTheorems.FinTypeQE)
include h
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (hPush : ResDivPushStatement) : ArithmeticPoincareLelongFormula :=
  poincareLelong_of_resolution_pushforward (resExists_of_hironaka h) resBridge hPush
end ReciprocityTheory.ChartRestriction.G.Geo
