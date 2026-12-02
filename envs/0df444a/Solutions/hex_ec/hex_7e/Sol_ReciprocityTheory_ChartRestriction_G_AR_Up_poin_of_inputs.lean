-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.poin_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:22:23.386067+00:00
-- url     : https://prove2.me/submissions/bcbddea8-cb34-4116-9081-c2da77f92b12

import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Theorems.hex_80.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_ball_of
import Theorems.hex_d7.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_loc_of
import Theorems.hex_39.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_poin_of
import Theorems.hex_5d.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_subMeanLoc_of
import Theorems.hex_9d.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_subMean_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution (hLU : LUStatement (E := E)) (hS : PoinPf.SumBallStatement (E := E))
    (hF : PoinPf.FFStatement (E := E)) : PoinStatement (E := E) :=
  PoinPf.poin_of (PoinPf.loc_of (PoinPf.subMeanLoc_of hLU) hS)
    (PoinPf.ball_of PoinPf.subMean_holds hS) hF
end ReciprocityTheory.ChartRestriction.G.AR.Up
