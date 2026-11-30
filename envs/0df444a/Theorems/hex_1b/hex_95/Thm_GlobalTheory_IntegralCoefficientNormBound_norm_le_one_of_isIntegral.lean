-- Prove2me | Theorems.hex_1b.hex_95.Thm_GlobalTheory_IntegralCoefficientNormBound_norm_le_one_of_isIntegral
-- name    : GlobalTheory.IntegralCoefficientNormBound.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:02:41.404538+00:00
-- url     : https://prove2.me/theorems/1b953b74-d5e4-41fd-a102-a254a2b00877
-- title:
--   Integral Coefficient Norm Bound: norm le one of is Integral
-- statement:
--   The Integral Coefficient Norm Bound construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffNormLeOne.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffNormLeOne.lean#L14-L46

import Mathlib
import Definitions.hex_b9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralCoefficientNormBound
open Polynomial

theorem GlobalTheory.IntegralCoefficientNormBound.norm_le_one_of_isIntegral :
    ∀ (l : ℕ) [inst : Fact (Nat.Prime l)] (x : PadicAlgCl l), IsIntegral ℤ_[l] x → ‖x‖ ≤ (1 : ℝ) := by sorry
