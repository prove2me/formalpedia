-- Prove2me | Theorems.hex_2a.hex_90.Thm_UpperTheory_exists_pow_dvd_sub_of_two_pow_dvd_sub_one
-- name    : UpperTheory.exists_pow_dvd_sub_of_two_pow_dvd_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:13:55.980018+00:00
-- url     : https://prove2.me/theorems/2a90ae81-ff6a-4702-99bf-995d5e45deb0
-- title:
--   Upper Theory: exists pow dvd sub of two pow dvd sub one
-- statement:
--   The Upper Theory construction uses the exists pow dvd sub of two pow dvd sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/ExistsPowDvdSubOfTwoPowDvdSubOne.lean#L3-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/ExistsPowDvdSubOfTwoPowDvdSubOne.lean#L3-L49

import Mathlib
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_ExistsPowDvdSubOfTwoPowDvdSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.exists_pow_dvd_sub_of_two_pow_dvd_sub_one :
    ∀ (Q a c : ℤ) (e n : ℕ), 2 ≤ e → Odd a → Q = 1 + 2 ^ e * a → (2 : ℤ) ^ e ∣ c - 1 → ∃ i : ℕ, (2 : ℤ) ^ n ∣ Q ^ i - c := by sorry
