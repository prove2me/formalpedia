-- Prove2me | solution 1 for LateralTheory.KummerTheory.FivePf.Five_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:08.200018+00:00
-- url     : https://prove2.me/submissions/225fc43e-d8ce-40ea-8b1c-3a842e353e0c

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_d9.hex_b7.Def_Development_EtaleCohomology_KummerTheory_FivePf
import Theorems.hex_a4.hex_d5.Thm_LateralTheory_KummerTheory_FivePf_five_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.FivePf
open LateralTheory.KummerTheory.ContCut
variable {K : Type 1} [Category.{0} K]
variable {J : Type} [SmallCategory J] {D : J ⥤ K}
namespace LateralTheory.KummerTheory.FivePf
theorem _root_.solution : LateralTheory.KummerTheory.ContCut.Five := by
  intro J _ _ K _ X U V W ⟨S⟩ D c hU hV hW n
  have := five_succ X U V W S c hU hV hW (n - 1)
  rwa [sub_add_cancel] at this
end LateralTheory.KummerTheory.FivePf
