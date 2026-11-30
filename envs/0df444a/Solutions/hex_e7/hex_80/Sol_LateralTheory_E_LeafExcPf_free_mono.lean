-- Prove2me | solution 1 for LateralTheory.E.LeafExcPf.free_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:43.959889+00:00
-- url     : https://prove2.me/submissions/1952cf7e-a599-4ceb-9021-871880f552e5

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
import Theorems.hex_be.hex_10.Thm_LateralTheory_E_LeafExcPf_mono_freePresheaf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf
variable (R : Type) [CommRing R]
namespace LateralTheory.E.LeafExcPf
theorem _root_.solution {X Y : PSh} (g : X ⟶ Y) [Mono g] : Mono ((free R).map g) := by
  have := mono_freePresheaf_map R g
  change Mono ((presheafToSheaf _ _).map ((freeP R).map g))
  infer_instance
end LateralTheory.E.LeafExcPf
