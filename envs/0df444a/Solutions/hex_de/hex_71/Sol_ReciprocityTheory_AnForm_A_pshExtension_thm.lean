-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.pshExtension_thm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:26:27.455351+00:00
-- url     : https://prove2.me/submissions/a442ca12-8203-4f64-9243-a40c32743bc5

import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Theorems.hex_57.hex_be.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_isPsh
import Theorems.hex_e1.hex_59.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_part_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology MeasureTheory
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution : PshExtensionStatement := by
  intro D S U u C hU hU1 hc hpsh hg
  exact ⟨PlurisubharmonicExtension.part_a hU hU1 hc hpsh hg, fun κ => PlurisubharmonicExtension.vext_isPsh hU hU1 hc hpsh hg⟩
end ReciprocityTheory.AnForm.A
