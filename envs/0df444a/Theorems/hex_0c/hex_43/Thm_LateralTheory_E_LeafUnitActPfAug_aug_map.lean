-- Prove2me | Theorems.hex_0c.hex_43.Thm_LateralTheory_E_LeafUnitActPfAug_aug_map
-- name    : LateralTheory.E.LeafUnitActPfAug.aug_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:56:35.263645+00:00
-- url     : https://prove2.me/theorems/0c43f1ee-8419-514b-bf24-8b643207d618
-- title:
--   Leaf Unit Act Pf Aug: aug map
-- statement:
--   The Leaf Unit Act Pf Aug construction uses the aug map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitActPfAug.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitActPfAug.lean#L25-L34

import Definitions.hex_1c.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPf
import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitActPfAug

theorem LateralTheory.E.LeafUnitActPfAug.aug_map (q : ℕ) {A B : CommRingCat.{0}} (f : A ⟶ B) (x : (twF q 0).obj A) :
    aug q B (((twF q 0).map f).hom x) = aug q A x := by sorry
