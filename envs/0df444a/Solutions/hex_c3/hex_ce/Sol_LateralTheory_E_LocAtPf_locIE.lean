-- Prove2me | solution 1 for LateralTheory.E.LocAtPf.locIE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:14.302494+00:00
-- url     : https://prove2.me/submissions/f852a7e1-7b0e-4505-afe3-19b3895aa828

import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_1f.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LocAtPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.LocAtPf
variable {A : Type} [CommRing A] (S : Submonoid A)
variable (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B]
namespace LateralTheory.E.LocAtPf
theorem _root_.solution (S : Submonoid A) (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B] :
    IE (CommRingCat.ofHom (algebraMap A B)) := by
  refine ⟨DivIdx S, inferInstance, inferInstance, Dg S, tN S, sN S B, isColim S B, fun a => ⟨?_, ?_⟩⟩
  · show RingHom.Etale (CommRingCat.Hom.hom (CommRingCat.ofHom (algebraMap A (Localization.Away (a.val : A)))))
    rw [CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
    infer_instance
  · apply CommRingCat.hom_ext; ext x
    exact sApp_tN S B a x
end LateralTheory.E.LocAtPf
