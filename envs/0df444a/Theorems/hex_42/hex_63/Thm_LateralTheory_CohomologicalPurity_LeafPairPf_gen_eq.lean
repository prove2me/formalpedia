-- Prove2me | Theorems.hex_42.hex_63.Thm_LateralTheory_CohomologicalPurity_LeafPairPf_gen_eq
-- name    : LateralTheory.CohomologicalPurity.LeafPairPf.gen_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:19.034136+00:00
-- url     : https://prove2.me/theorems/42633021-295d-51cd-b604-40afc16f1fe7
-- title:
--   Leaf Pair Pf: gen eq
-- statement:
--   The Leaf Pair Pf construction uses the gen eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPairPf.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPairPf.lean#L23-L31

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Definitions.hex_88.hex_5c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPairPf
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

theorem LateralTheory.CohomologicalPurity.LeafPairPf.gen_eq {R : Type} [CommRing R] {G : Shv R} {X V : Scheme.{0}} (m : (free R).obj (yoneda.obj X) ⟶ G)
    (g : V ⟶ X) : (m.hom.app (op V)).hom (freeGen R (yoneda.obj X) V g) = Sec.res g (DictPf.ev m) := by sorry
