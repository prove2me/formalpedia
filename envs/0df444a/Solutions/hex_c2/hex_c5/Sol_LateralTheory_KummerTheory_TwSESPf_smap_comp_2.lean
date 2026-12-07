-- Prove2me | solution 2 for LateralTheory.KummerTheory.TwSESPf.smap_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:37:18.834883+00:00
-- url     : https://prove2.me/submissions/e4c95562-1eb8-4b74-aad6-65a169fb64ef

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_7c.hex_6f.Def_Development_EtaleCohomology_KummerTheory_TwSESPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwSESPf
open LateralTheory.KummerTheory.BockCut
theorem solution {R : Type} [CommRing R] {F G H : Shv R} (f : F ⟶ G) (g : G ⟶ H) {U : Scheme.{0}}
    (x : Sec F U) : Sec.map (f ≫ g) x = Sec.map g (Sec.map f x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
