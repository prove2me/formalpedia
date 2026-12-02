-- Prove2me | solution 1 for LateralTheory.E.PushGluePf.pull_iso_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:16:35.927352+00:00
-- url     : https://prove2.me/submissions/a7391380-20bd-487d-8cb3-6417cec44aab

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_c5.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_PushGluePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.PushGluePf
namespace LateralTheory.E.PushGluePf
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (n : ℤ) {E E' : Spc} (g : E ⟶ E') [IsIso g] :
    Function.Bijective (pull R g F n) := by
  have h1 : ∀ x, pull R (inv g) F n (pull R g F n x) = x := fun x => by
    rw [← pull_comp, IsIso.inv_hom_id, pull_id]
  have h2 : ∀ x, pull R g F n (pull R (inv g) F n x) = x := fun x => by
    rw [← pull_comp, IsIso.hom_inv_id, pull_id]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩
end LateralTheory.E.PushGluePf
