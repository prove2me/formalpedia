-- Prove2me | Theorems.hex_2f.hex_4a.Thm_GlobalTheory_exists_pow_mem_of_mul_mem_pow
-- name    : GlobalTheory.exists_pow_mem_of_mul_mem_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:29.515572+00:00
-- url     : https://prove2.me/theorems/2f4a4141-6413-5538-9516-bcb2c9357006
-- title:
--   Global Theory: exists pow mem of mul mem pow
-- statement:
--   The Global Theory construction uses the exists pow mem of mul mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ExistsLeMemPowOfMulMemPowOfNonZeroDivisor.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ExistsLeMemPowOfMulMemPowOfNonZeroDivisor.lean#L6-L9

import Mathlib
import Definitions.hex_d8.hex_ea.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPowMemOfMulMemPow
import Definitions.hex_20.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsLeMemPowOfMulMemPowOfNonZeroDivisor
import Theorems.hex_00.hex_83.Thm_UpperTheory_Reformulated_B_Qg1_exists_pow_mem_of_mul_mem_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_pow_mem_of_mul_mem_pow :
    ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (m : Ideal A) (δ : A),
      (∀ a, δ * a = 0 → a = 0) → ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ ∀ a, δ * a ∈ m ^ k → a ∈ m ^ j := by sorry
