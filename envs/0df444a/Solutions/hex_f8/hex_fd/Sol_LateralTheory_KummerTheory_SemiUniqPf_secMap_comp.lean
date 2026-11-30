-- Prove2me | solution 1 for LateralTheory.KummerTheory.SemiUniqPf.secMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:23.046759+00:00
-- url     : https://prove2.me/submissions/49aa4cf2-e70d-4cfd-86d7-a3996ccb8a64

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_63.hex_b9.Def_Development_EtaleCohomology_KummerTheory_SemiUniqPf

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.SemiUniqPf
namespace LateralTheory.KummerTheory.SemiUniqPf
theorem _root_.solution {R : Type} [CommRing R] {F G M : Shv R} (f : F ⟶ G) (g : G ⟶ M) {U : Scheme.{0}} (a : Sec F U) :
    Sec.map (f ≫ g) a = Sec.map g (Sec.map f a) := rfl
end LateralTheory.KummerTheory.SemiUniqPf
