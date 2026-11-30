-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.isIso_specMap_of_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:39:41.372425+00:00
-- url     : https://prove2.me/submissions/50dfa6a9-6420-4dd8-a878-d4e6760c5e9f

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_e1.hex_b8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocIsoPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hb : Function.Bijective f) :
    IsIso (Spec.map (CommRingCat.ofHom f)) := by
  have : IsIso (CommRingCat.ofHom f) := (RingEquiv.ofBijective f hb).toCommRingCatIso.isIso_hom
  infer_instance
end LateralTheory.CohomologicalPurity.TubeCut
