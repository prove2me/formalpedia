-- Prove2me | Theorems.hex_16.hex_c0.Thm_GlobalTheory_choose_rank_ratio_le
-- name    : GlobalTheory.choose_rank_ratio_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:43:51.463076+00:00
-- url     : https://prove2.me/theorems/16c0e134-93b2-5225-8a06-7483104e2976
-- title:
--   Global Theory: choose rank ratio le
-- statement:
--   The Global Theory construction uses the choose rank ratio le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChooseAddLePowMulChooseAdd.lean#L54-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChooseAddLePowMulChooseAdd.lean#L54-L118

import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChooseAddLePowMulChooseAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators Matrix
open Polynomial
open GlobalTheory

theorem GlobalTheory.choose_rank_ratio_le :
    ∀ (D T a : ℕ) (ρ : ℝ), 2 ≤ D → 20 * D ≤ T → 0 ≤ ρ → ρ ≤ 1 / 4 → (a : ℝ) ≤ ((T : ℝ) + D + 4) / (1 - ρ) → (D : ℝ) * (2 * D + 5 + ρ * T) / ((1 - ρ) * (T - D)) ≤ 1 / 10 → (((a + D).choose D : ℕ) : ℝ) ≤ (1 + (7 * (D : ℝ) ^ 2 / T + 3 / 2 * D * ρ)) * (((T - 1).choose D : ℕ) : ℝ) := by sorry
