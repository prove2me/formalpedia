-- Prove2me | solution 1 for LateralTheory.E.ColimHensPf.phi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:02:45.233415+00:00
-- url     : https://prove2.me/submissions/813947ba-6a7c-4103-ba5b-25d2080537fc

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
import Theorems.hex_40.hex_c2.Thm_LateralTheory_E_ColimHensPf_beta_nat
import Theorems.hex_12.hex_70.Thm_LateralTheory_E_ColimHensPf_iota_nat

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
theorem _root_.solution (c : Cocone D) (j : J) (b : B) : (c.ι.app j).hom ((β.app j).hom b) = phi β c b := by
  let j0 := (IsFiltered.nonempty (C := J)).some
  show _ = (c.ι.app j0).hom ((β.app j0).hom b)
  rw [← iota_nat c (IsFiltered.leftToMax j j0), ← iota_nat c (IsFiltered.rightToMax j j0), beta_nat, beta_nat]
end LateralTheory.E.ColimHensPf
