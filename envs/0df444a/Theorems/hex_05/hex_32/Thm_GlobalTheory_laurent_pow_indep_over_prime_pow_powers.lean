-- Prove2me | Theorems.hex_05.hex_32.Thm_GlobalTheory_laurent_pow_indep_over_prime_pow_powers
-- name    : GlobalTheory.laurent_pow_indep_over_prime_pow_powers
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:32:30.328322+00:00
-- url     : https://prove2.me/theorems/0532923b-9b82-53e9-b031-eaf802d93a10
-- title:
--   Global Theory: laurent pow indep over prime pow powers
-- statement:
--   The Global Theory construction uses the laurent pow indep over prime pow powers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusPowerBasisIndependent.lean#L32-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusPowerBasisIndependent.lean#L32-L56

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusPowerBasisIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
open GlobalTheory

theorem GlobalTheory.laurent_pow_indep_over_prime_pow_powers :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ℕ → LaurentSeries (ZMod p)), ∑ i ∈ Finset.range (p ^ n), c i ^ (p ^ n) * (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ i = 0 → ∀ i < p ^ n, c i = 0 := by sorry
