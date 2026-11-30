-- Prove2me | Theorems.hex_0a.hex_d8.Thm_GlobalTheory_SUCong_LevKer_pow_cancel
-- name    : GlobalTheory.SUCong.LevKer.pow_cancel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:07:58.81697+00:00
-- url     : https://prove2.me/theorems/0ad89c85-4404-5b70-8ac8-5ce2a34bdf03
-- title:
--   Lev Ker: pow cancel
-- statement:
--   The Lev Ker construction uses the pow cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapEqZeroIff.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapEqZeroIff.lean#L9-L17

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_78.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.LevKer
variable {A : Type} [CommRing A]

theorem GlobalTheory.SUCong.LevKer.pow_cancel (ϖ : A) (hϖ : ∀ a : A, ϖ * a = 0 → a = 0) (k : ℕ) (a b : A)
    (h : ϖ ^ k * a = ϖ ^ k * b) : a = b := by sorry
