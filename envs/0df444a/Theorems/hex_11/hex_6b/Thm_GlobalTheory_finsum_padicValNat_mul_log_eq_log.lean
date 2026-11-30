-- Prove2me | Theorems.hex_11.hex_6b.Thm_GlobalTheory_finsum_padicValNat_mul_log_eq_log
-- name    : GlobalTheory.finsum_padicValNat_mul_log_eq_log
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:34.626605+00:00
-- url     : https://prove2.me/theorems/116b26bb-a5a8-596b-889e-78bdc0b610f4
-- title:
--   Global Theory: finsum padic Val Nat mul log eq log
-- statement:
--   The Global Theory construction uses the finsum padic Val Nat mul log eq log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPadicValNatLogEqLog.lean#L6-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPadicValNatLogEqLog.lean#L6-L27

import Mathlib
import Definitions.hex_19.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatLogEqLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.finsum_padicValNat_mul_log_eq_log :
    ∀ m : ℕ, m ≠ 0 → (Function.support fun p : ℕ => if p.Prime then (padicValNat p m : ℝ) * Real.log p else 0).Finite ∧ ∑ᶠ p : ℕ, (if p.Prime then (padicValNat p m : ℝ) * Real.log p else 0) = Real.log m := by sorry
