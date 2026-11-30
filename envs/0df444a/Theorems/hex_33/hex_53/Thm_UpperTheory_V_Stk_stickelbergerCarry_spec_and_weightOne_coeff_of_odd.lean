-- Prove2me | Theorems.hex_33.hex_53.Thm_UpperTheory_V_Stk_stickelbergerCarry_spec_and_weightOne_coeff_of_odd
-- name    : UpperTheory.V.Stk.stickelbergerCarry_spec_and_weightOne_coeff_of_odd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:20:40.316871+00:00
-- url     : https://prove2.me/theorems/33538ae2-d570-4be0-bde2-201f93f01af1
-- title:
--   Stk: stickelberger Carry spec and weight One coeff of odd
-- statement:
--   The Stk construction uses the stickelberger Carry spec and weight One coeff of odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/StickelbergerCarrySpecAndWeightOneCoeffOfOdd.lean#L5-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/StickelbergerCarrySpecAndWeightOneCoeffOfOdd.lean#L5-L42

import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
import Definitions.hex_30.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_StickelbergerCarrySpecAndWeightOneCoeffOfOdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.Stk

theorem UpperTheory.V.Stk.stickelbergerCarry_spec_and_weightOne_coeff_of_odd :
    ∀ (M a : ℕ) [NeZero M], a.Coprime M → ∀ b : ZMod M,
      (a : ℤ) * ((yCl a b).val : ℤ) = (b.val : ℤ) + (M : ℤ) * jv M a b ∧ (Odd a → Eva M 1 a b = (Eone M a b : ℚ)) := by sorry
