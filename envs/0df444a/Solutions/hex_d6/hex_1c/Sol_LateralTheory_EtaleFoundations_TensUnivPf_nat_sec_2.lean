-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.TensUnivPf.nat_sec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:38:24.766488+00:00
-- url     : https://prove2.me/submissions/b2bfe263-ae0e-453f-b50d-fd58ebb79a6a

import Definitions.hex_8b.hex_83.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairUniversalProperty
import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensUnivPf
theorem solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (e : V ⟶ U) (z : Sec F U) :
    Sec.res e (Sec.map φ z) = Sec.map φ (Sec.res e z) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
