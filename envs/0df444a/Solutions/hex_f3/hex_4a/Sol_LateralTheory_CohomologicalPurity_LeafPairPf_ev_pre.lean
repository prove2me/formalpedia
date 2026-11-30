-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafPairPf.ev_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:55:57.790315+00:00
-- url     : https://prove2.me/submissions/b8b52fb6-4bc1-4405-9220-7c0724b3141f

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Definitions.hex_88.hex_5c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPairPf
import Theorems.hex_42.hex_63.Thm_LateralTheory_CohomologicalPurity_LeafPairPf_gen_eq
import Theorems.hex_af.hex_b6.Thm_LateralTheory_KummerTheory_FlasquePf_freeGen_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.KummerTheory.FlasquePf
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafPairPf
namespace LateralTheory.CohomologicalPurity.LeafPairPf
theorem _root_.solution {R : Type} [CommRing R] {G : Shv R} {Y X : Scheme.{0}} (f : Y ⟶ X)
    (m : (free R).obj (yoneda.obj X) ⟶ G) : DictPf.ev ((free R).map (yoneda.map f) ≫ m) = Sec.res f (DictPf.ev m) := by
  rw [← gen_eq]
  change (m.hom.app (op Y)).hom ((((free R).map (yoneda.map f)).hom.app (op Y)).hom (freeGen R (yoneda.obj Y) Y (𝟙 Y))) = _
  rw [freeGen_map]
  congr 2
end LateralTheory.CohomologicalPurity.LeafPairPf
