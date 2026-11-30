-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.off_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:29:10.158008+00:00
-- url     : https://prove2.me/submissions/619d928b-5ceb-42fc-b956-721cb4495979

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I : Ideal A) :
    off B (I.map φ) = Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ off A I := by
  ext y
  change ¬ ((I.map φ : Set B) ⊆ (y : PrimeSpectrum B).asIdeal) ↔ ¬ ((I : Set A) ⊆ ((y : PrimeSpectrum B).asIdeal.comap φ))
  exact not_congr Ideal.map_le_iff_le_comap
end LateralTheory.CohomologicalPurity.Cl
