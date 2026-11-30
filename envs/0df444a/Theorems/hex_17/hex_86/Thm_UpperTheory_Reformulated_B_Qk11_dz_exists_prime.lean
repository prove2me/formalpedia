-- Prove2me | Theorems.hex_17.hex_86.Thm_UpperTheory_Reformulated_B_Qk11_dz_exists_prime
-- name    : UpperTheory.Reformulated.B.Qk11.dz_exists_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:46.452811+00:00
-- url     : https://prove2.me/theorems/17866698-5c89-5852-853f-2f821094e909
-- title:
--   Qk11: dz exists prime
-- statement:
--   The Qk11 construction uses the dz exists prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DzExistsPrime.lean#L3-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DzExistsPrime.lean#L3-L23

import Mathlib
import Definitions.hex_1a.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DzExistsPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk11.dz_exists_prime :
    ∀
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℕ),
    n ≠ (0 : ℕ) →
      (↑n : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal →
        ∃ (p : ℕ), Nat.Prime p ∧ p ∣ n ∧ (↑p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal := by sorry
