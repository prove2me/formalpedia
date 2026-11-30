-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.plCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:43:14.539403+00:00
-- url     : https://prove2.me/submissions/77d492e4-1a48-401b-83bc-ada659be5687

import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_4a.hex_ab.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenSt
import Definitions.hex_cc.hex_c9.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveB
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurve
import Theorems.hex_d9.hex_5b.Thm_ReciprocityTheory_AnForm_M_PLC_plc_global

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory FinHolAtlas
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.M
theorem _root_.solution : PoincareLelongCurveStatement := by
  intro X _ _ _ A L s r m p _ hL hs hsnc v hv
  exact PLC.plc_global A L s m p hL hs hsnc v hv
end ReciprocityTheory.AnForm.M
