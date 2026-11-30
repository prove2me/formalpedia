-- Prove2me | Theorems.hex_1e.hex_94.Thm_GlobalTheory_FinGL_sum_numBlockSets_mul_gamma_two_sided_bounds
-- name    : GlobalTheory.FinGL.sum_numBlockSets_mul_gamma_two_sided_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:14:40.653241+00:00
-- url     : https://prove2.me/theorems/1e9493f7-8115-5041-9e1e-2ee0934285f8
-- title:
--   Fin GL: sum num Block Sets mul gamma two sided bounds
-- statement:
--   The Fin GL construction uses the sum num Block Sets mul gamma two sided bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNumBlockSetsMulGammaTwoSidedBounds.lean#L91-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNumBlockSetsMulGammaTwoSidedBounds.lean#L91-L126

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_19.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNumBlockSetsMulGammaTwoSidedBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
open GlobalTheory GlobalTheory.FinGL

theorem GlobalTheory.FinGL.sum_numBlockSets_mul_gamma_two_sided_bounds : ∀ (r k q : ℕ) (b : Fin r → ℕ), 1 ≤ k → 1 ≤ r → r ≤ q → 2 ≤ q → (q : ℝ) ^ k * (1 - 1 / (q : ℝ)) ≤ ((∑ j ∈ Finset.range (k + 1), splitDoublingNBlock b j * gam q (k - j) : ℕ) : ℝ) ∧ ((∑ j ∈ Finset.range (k + 1), splitDoublingNBlock b j * gam q (k - j) : ℕ) : ℝ) ≤ (q : ℝ) ^ k * (1 + (2 * (r : ℝ) - 1) / (q : ℝ)) := by sorry
