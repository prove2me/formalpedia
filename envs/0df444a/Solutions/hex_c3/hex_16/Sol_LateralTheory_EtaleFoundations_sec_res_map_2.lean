-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.sec_res_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:14:27.634504+00:00
-- url     : https://prove2.me/submissions/3352a4f9-76be-48a4-9d58-4330dd53cf87

import Definitions.hex_ca.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassSpecificationOfExistenceNaturali
import Definitions.hex_e6.hex_f4.Def_Development_EtaleCohomology_TateTwists_KumExistsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]
theorem solution {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.res g (Sec.map φ x) = Sec.map φ (Sec.res g x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
