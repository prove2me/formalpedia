-- Prove2me | solution 1 for LateralTheory.KummerTheory.AlgExtPf.eqv_fst_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:06.280127+00:00
-- url     : https://prove2.me/submissions/9b2506fc-466b-4b18-90e0-c2817f2c10e6

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_43.hex_b1.Def_Development_EtaleCohomology_KummerTheory_AlgExtPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AlgExtPf
variable {R : Type} [CommRing R] (F : Shv R)
namespace LateralTheory.KummerTheory.AlgExtPf
theorem _root_.solution {X Z W : Scheme.{0}} (f : X ⟶ Z) {h h' : W ⟶ Z} (e : h = h') :
    Eqv R (sch.map (pullback.fst f h)) F → Eqv R (sch.map (pullback.fst f h')) F := by
  subst e; exact id
end LateralTheory.KummerTheory.AlgExtPf
