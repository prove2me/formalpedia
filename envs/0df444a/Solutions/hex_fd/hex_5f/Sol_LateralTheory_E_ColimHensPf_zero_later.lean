-- Prove2me | solution 1 for LateralTheory.E.ColimHensPf.zero_later
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:01:52.875143+00:00
-- url     : https://prove2.me/submissions/5fc40fd0-aec2-4bd1-83b0-1b2c9a4c6dbb

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
import Theorems.hex_44.hex_f9.Thm_LateralTheory_E_ColimHensPf_eq_later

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
variable (hc : IsColimit c)
include hc
namespace LateralTheory.E.ColimHensPf
theorem _root_.solution {j : J} (x : D.obj j) (h : (c.ι.app j).hom x = 0) :
    ∃ (j' : J) (f : j ⟶ j'), (D.map f).hom x = 0 := by
  obtain ⟨j', f, hf⟩ := eq_later hc x 0 (by rw [h, map_zero])
  exact ⟨j', f, by rw [hf, map_zero]⟩
end LateralTheory.E.ColimHensPf
