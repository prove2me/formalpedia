-- Prove2me | solution 1 for LateralTheory.E.ColimHensPf.mapI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:02:40.974893+00:00
-- url     : https://prove2.me/submissions/fcae03ac-d712-4485-9eec-618c8140c553

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
import Theorems.hex_40.hex_c2.Thm_LateralTheory_E_ColimHensPf_beta_nat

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
open LateralTheory LateralTheory.E LateralTheory.E.ColimHensPf
variable {B : Type} [CommRing B] {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}}
  (β : (Functor.const J).obj (CommRingCat.of B) ⟶ D) {c : Cocone D}
namespace LateralTheory.E.ColimHensPf
theorem _root_.solution (I : Ideal B) {j j' : J} (f : j ⟶ j') {x : D.obj j} (hx : x ∈ I.map (β.app j).hom) :
    (D.map f).hom x ∈ I.map (β.app j').hom := by
  have h : (D.map f).hom.comp (β.app j).hom = (β.app j').hom := RingHom.ext (beta_nat β f)
  have := Ideal.mem_map_of_mem (D.map f).hom hx
  rwa [Ideal.map_map, h] at this
end LateralTheory.E.ColimHensPf
