-- Prove2me | Theorems.hex_10.hex_99.Thm_GlobalTheory_TorsorColim_exists_common_under
-- name    : GlobalTheory.TorsorColim.exists_common_under
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:26:07.505439+00:00
-- url     : https://prove2.me/theorems/1099709c-0a54-587e-b05f-c5cba07bd8ef
-- title:
--   Torsor Colim: exists common under
-- statement:
--   The Torsor Colim construction uses the exists common under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZmodActionModelOfIsColimitFiltered.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZmodActionModelOfIsColimitFiltered.lean#L8-L14

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsColimitPushoutUnder
import Definitions.hex_7b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodActionModelOfIsColimitFiltered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.TorsorColim

theorem GlobalTheory.TorsorColim.exists_common_under {K : Type} [SmallCategory K] [IsFiltered K] {I : Type} [Finite I]
    (k : K) (l : I → K) (f : ∀ i, k ⟶ l i) :
    ∃ (m : K) (p : k ⟶ m) (r : ∀ i, l i ⟶ m), ∀ i, f i ≫ r i = p := by sorry
