-- Prove2me | Theorems.hex_03.hex_bf.Thm_GlobalTheory_norm_coeff_natDegree_sub_le_pow_of_roots_le
-- name    : GlobalTheory.norm_coeff_natDegree_sub_le_pow_of_roots_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:46:13.611854+00:00
-- url     : https://prove2.me/theorems/03bfb6b6-c9f9-4d34-a757-080daa85b71f
-- title:
--   Global Theory: norm coeff nat Degree sub le pow of roots le
-- statement:
--   The Global Theory construction uses the norm coeff nat Degree sub le pow of roots le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMultisetSumLeOfForallLeUltrametric.lean#L29-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMultisetSumLeOfForallLeUltrametric.lean#L29-L50

import Mathlib
import Definitions.hex_b8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMultisetSumLeOfForallLeUltrametric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.norm_coeff_natDegree_sub_le_pow_of_roots_le (K : Type) [NormedField K]
    [IsUltrametricDist K] [IsAlgClosed K] (Q : Polynomial K) (hQ : Q.Monic) (B : ℝ)
    (hB : ∀ r : K, Q.IsRoot r → ‖r‖ ≤ B) (i : ℕ) (hi : i ≤ Q.natDegree) :
    ‖Q.coeff (Q.natDegree - i)‖ ≤ B ^ i := by sorry
