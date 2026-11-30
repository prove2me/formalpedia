-- Prove2me | Theorems.hex_3e.hex_8c.Thm_LateralTheory_CohomologicalPurity_TubeCut_LocBasePf_lift_map
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LocBasePf.lift_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:25.531941+00:00
-- url     : https://prove2.me/theorems/3e8cac52-7d65-5a83-abdc-ce1be5663fbb
-- title:
--   Loc Base Pf: lift map
-- statement:
--   The Loc Base Pf construction uses the lift map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocBasePf.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocBasePf.lean#L84-L87

import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
import Definitions.hex_67.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocBasePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.LocBasePf
variable {J : Type} [Preorder J] (D : J ⥤ Scheme.{0}) {X : Scheme.{0}} (c : ∀ j, D.obj j ⟶ X)
  (hc : Coc (D ⋙ yoneda) fun j => yoneda.map (c j)) {Y : Scheme.{0}} (g : Y ⟶ X)
include hc

theorem LateralTheory.CohomologicalPurity.TubeCut.LocBasePf.lift_map {j k : J} (f : j ⟶ k) {V : Scheme.{0}} (a : V ⟶ D.obj j) (b : V ⟶ D.obj k) (y : V ⟶ Y)
    (ha : a ≫ c j = y ≫ g) (hb : b ≫ c k = y ≫ g) (hab : a ≫ D.map f = b) :
    (pullback.lift a y ha : V ⟶ (D' D c hc g).obj j) ≫ (D' D c hc g).map f = pullback.lift b y hb := by sorry
