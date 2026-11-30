-- Prove2me | Theorems.hex_37.hex_06.Thm_GlobalTheory_T_prod_primesBelow_inv_one_sub_rpow_two_mul_le
-- name    : GlobalTheory.T.prod_primesBelow_inv_one_sub_rpow_two_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:32:38.752278+00:00
-- url     : https://prove2.me/theorems/3706be6f-36c7-5d00-8914-041c5f5bb66c
-- title:
--   T: prod primes Below inv one sub rpow two mul le
-- statement:
--   The T construction uses the prod primes Below inv one sub rpow two mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowZetaTwoAddLeTwoStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowZetaTwoAddLeTwoStatement.lean#L5-L6

import Mathlib
import Definitions.hex_66.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowZetaTwoAddLeTwo
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowZetaTwoAddLeTwoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_primesBelow_inv_one_sub_rpow_two_mul_le : ∀ (s : ℝ), 0 ≤ s → ∀ N : ℕ, ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ) ^ (2 * (1 + s)))⁻¹ ≤ 2 := by sorry
