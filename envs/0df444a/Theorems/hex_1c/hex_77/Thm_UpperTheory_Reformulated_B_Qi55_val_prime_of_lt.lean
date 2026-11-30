-- Prove2me | Theorems.hex_1c.hex_77.Thm_UpperTheory_Reformulated_B_Qi55_val_prime_of_lt
-- name    : UpperTheory.Reformulated.B.Qi55.val_prime_of_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:43.181275+00:00
-- url     : https://prove2.me/theorems/1c77023a-441a-4f50-951a-9f95d3051920
-- title:
--   Qi55: val prime of lt
-- statement:
--   The Qi55 construction uses the val prime of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ValPrimeOfLt.lean#L3-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ValPrimeOfLt.lean#L3-L23

import Mathlib
import Definitions.hex_f0.hex_e5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ValPrimeOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi55.val_prime_of_lt :
    ∀ {Ω : Type} [inst : Field Ω]
    (A : ValuationSubring Ω) (n : ℕ),
    n ≠ (0 : ℕ) →
      (A.valuation : Ω → A.ValueGroup) (↑n : Ω) < (1 : A.ValueGroup) →
        ∃ (t : ℕ), Nat.Prime t ∧ t ∣ n ∧ (A.valuation : Ω → A.ValueGroup) (↑t : Ω) < (1 : A.ValueGroup) := by sorry
