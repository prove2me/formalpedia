-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.stInvCC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:06:01.955733+00:00
-- url     : https://prove2.me/submissions/acbc5bd0-9c90-4ad6-a86f-6524504afeb5

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
import Theorems.hex_97.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution : StInvCC := by
  intro k r Wp _ _ _ D X _ _ γ hγ
  exact InvCC.main k r D.z γ hγ
end ReciprocityTheory.ChartRestriction.DS.Mult1
