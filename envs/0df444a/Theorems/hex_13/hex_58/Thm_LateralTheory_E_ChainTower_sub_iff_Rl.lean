-- Prove2me | Theorems.hex_13.hex_58.Thm_LateralTheory_E_ChainTower_sub_iff_Rl
-- name    : LateralTheory.E.ChainTower.sub_iff_Rl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:08:36.117415+00:00
-- url     : https://prove2.me/theorems/1358478f-19db-5a53-8424-07cf55742179
-- title:
--   Chain Tower: sub iff Rl
-- statement:
--   The Chain Tower construction uses the sub iff Rl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L20-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L20-L50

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

theorem LateralTheory.E.ChainTower.sub_iff_Rl {A B : CochainComplex C ℤ} (φ : A ⟶ B) [HomologicalComplex.HasHomotopyCofiber φ]
    (M : CochainComplex C ℤ) (k m n : ℤ) (hk : k + 1 = m) (hm : m + 1 = n) :
    Subsingleton (CohomologyClass (mappingCone φ) M n) ↔ Rl φ M k m n := by sorry
