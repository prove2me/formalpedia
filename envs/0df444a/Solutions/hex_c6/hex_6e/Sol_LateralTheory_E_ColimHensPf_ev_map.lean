-- Prove2me | solution 1 for LateralTheory.E.ColimHensPf.ev_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:13.89613+00:00
-- url     : https://prove2.me/submissions/92caf3fe-0d0f-4d2d-9317-6d61f91b8432

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf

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
omit hc
namespace LateralTheory.E.ColimHensPf
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : Polynomial R) (b : R) :
    φ (p.eval b) = (p.map φ).eval (φ b) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
end LateralTheory.E.ColimHensPf
