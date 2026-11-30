-- Prove2me | Theorems.hex_1b.hex_88.Thm_LateralTheory_E_ChainTower_step
-- name    : LateralTheory.E.ChainTower.step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:08:41.183114+00:00
-- url     : https://prove2.me/theorems/1b88e1fb-5193-5d05-83d7-d6c9aeb4e810
-- title:
--   Chain Tower: step
-- statement:
--   The Chain Tower construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L88-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L88-L115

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

theorem LateralTheory.E.ChainTower.step {A B : CochainComplex C ℤ} (φ : A ⟶ B) (M : CochainComplex C ℤ) (k m n s : ℤ) (hk : k + 1 = m)
    (hm : m + 1 = n) (hE : El (φ.f s) M (s + k) (s + m) (s + n)) (h : Rs φ M k m n (s - 1)) : Rs φ M k m n s := by sorry
