-- Prove2me | Theorems.hex_1d.hex_80.Thm_LateralTheory_E_ChainTower_tower_body
-- name    : LateralTheory.E.ChainTower.tower_body
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:08:36.394693+00:00
-- url     : https://prove2.me/theorems/1d80b92d-da5a-5bcf-9a73-b51f7ae660de
-- title:
--   Chain Tower: tower body
-- statement:
--   The Chain Tower construction uses the tower body property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L196-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L196-L204

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

theorem LateralTheory.E.ChainTower.tower_body (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {E E' : Spc} (f : E ⟶ E')
    (h : ∀ p : ℕ, ∀ n : ℤ, n < c - p →
      Subsingleton (HK R (LateralTheory.E.LeafLevelPf.cone0 R (f.app (op (SimplexCategory.mk p)))) F n))
    (n : ℤ) (hn : n < c) : Subsingleton (HK R (mappingCone ((chains R).map f)) F n) := by sorry
