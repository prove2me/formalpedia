-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.prd_off_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:39:05.433547+00:00
-- url     : https://prove2.me/submissions/e81622bd-95b8-4ea7-a83d-1cd05868c53b

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) (J : Ideal B)
    (hJ : J ≤ I.map f) : off B J ≤ Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ off A I := by
  intro x hx h'
  apply hx
  change (J : Set B) ⊆ x.asIdeal
  have h'' : (I : Set A) ⊆ (Ideal.comap f x.asIdeal) := h'
  exact hJ.trans (Ideal.map_le_iff_le_comap.2 h'')
end LateralTheory.CohomologicalPurity.TubeCut
