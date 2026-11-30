-- Prove2me | solution 1 for LateralTheory.KummerTheory.FivePf.push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:36:05.77923+00:00
-- url     : https://prove2.me/submissions/03e3318c-4a9f-486b-a164-3b6b078089ec

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_d9.hex_b7.Def_Development_EtaleCohomology_KummerTheory_FivePf
import Theorems.hex_ea.hex_a1.Thm_LateralTheory_KummerTheory_FivePf_mapc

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
theorem _root_.solution (G : K ⥤ AddCommGrpCat.{1}) (c : Cocone D) {j k : J} (f : j ⟶ k) (y : G.obj (D.obj j)) :
    (G.map (c.ι.app k)).hom ((G.map (D.map f)).hom y) = (G.map (c.ι.app j)).hom y := by
  rw [mapc, c.w]
end LateralTheory.KummerTheory.FivePf
