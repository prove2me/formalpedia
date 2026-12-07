-- Prove2me | solution 2 for LateralTheory.KummerTheory.RedPostPf.sec_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:32:10.309489+00:00
-- url     : https://prove2.me/submissions/d142ebf4-d65a-42ee-9c3b-ed5d9926fe97

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_65.hex_9b.Def_Development_EtaleCohomology_KummerTheory_RedPostPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedPostPf
open LateralTheory.KummerTheory.BockCut
variable {S R : Type} [CommRing S] [CommRing R]
theorem solution {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (a b : Sec F U) :
    Sec.map φ (a + b) = Sec.map φ a + Sec.map φ b := by 
  first | rfl | exact map_add _ _ _ | (ext; rfl) | (ext _ _; rfl)
