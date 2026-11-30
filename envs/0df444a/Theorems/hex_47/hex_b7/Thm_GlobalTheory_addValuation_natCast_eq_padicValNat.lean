-- Prove2me | Theorems.hex_47.hex_b7.Thm_GlobalTheory_addValuation_natCast_eq_padicValNat
-- name    : GlobalTheory.addValuation_natCast_eq_padicValNat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:05.560252+00:00
-- url     : https://prove2.me/theorems/47b76ff4-9dc0-56c8-a371-4cb00dde3429
-- title:
--   Global Theory: add Valuation nat Cast eq padic Val Nat
-- statement:
--   The Global Theory construction uses the add Valuation nat Cast eq padic Val Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddValuationNatCastEqPadicValNat.lean#L5-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddValuationNatCastEqPadicValNat.lean#L5-L64

import Mathlib
import Definitions.hex_d0.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddValuationNatCastEqPadicValNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.addValuation_natCast_eq_padicValNat :
    ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ), p.Prime →
      v (p : C) = 1 → ∀ n : ℕ, n ≠ 0 →
        v (n : C) = (((padicValNat p n : ℕ) : ℝ) : WithTop ℝ) := by sorry
