-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.acycIffPf.map_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:31:58.391429+00:00
-- url     : https://prove2.me/submissions/f7779dd1-8af9-4b9f-a440-be13dcffd4f1

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_34.hex_c7.Def_Development_EtaleCohomology_TateTwists_acycIffPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.acycIffPf
variable {R : Type} [CommRing R]
theorem solution {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.map φ (Sec.res g x) = Sec.res g (Sec.map φ x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
