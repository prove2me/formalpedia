-- Prove2me | Theorems.hex_43.hex_fd.Thm_GlobalTheory_share_bound_of_jet_count
-- name    : GlobalTheory.share_bound_of_jet_count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:45:48.376801+00:00
-- url     : https://prove2.me/theorems/43fd21c7-d55a-4733-8221-bdbf5675e803
-- title:
--   Global Theory: share bound of jet count
-- statement:
--   The Global Theory construction uses the share bound of jet count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChooseMulOneSubLeChoose.lean#L58-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChooseMulOneSubLeChoose.lean#L58-L100

import Mathlib
import Definitions.hex_3d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChooseMulOneSubLeChoose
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

theorem GlobalTheory.share_bound_of_jet_count :
    ∀ (D T a : ℕ) (ρ δ d : ℝ), 2 ≤ D → D + 1 ≤ T → 0 ≤ ρ → ρ ≤ 1 / 2 → T + D + 3 ≤ a → (a : ℝ) ≤ ((T : ℝ) + D + 3) / (1 - ρ) → 0 ≤ δ → 0 ≤ d → d ≤ (((a + D).choose D : ℕ) : ℝ) * δ → (1 - 7 * ((D : ℝ) ^ 2 / T + D * ρ)) * d ≤ (((T - 1).choose D : ℕ) : ℝ) * δ := by sorry
