-- Prove2me | Theorems.hex_48.hex_8b.Thm_GlobalTheory_T_sum_add_inv_le_of_consecutiveRatio_bounds
-- name    : GlobalTheory.T.sum_add_inv_le_of_consecutiveRatio_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:08:38.507359+00:00
-- url     : https://prove2.me/theorems/488ba124-b6db-5d8d-a2f8-d7df00b067e6
-- title:
--   T: sum add inv le of consecutive Ratio bounds
-- statement:
--   The T construction uses the sum add inv le of consecutive Ratio bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAddInvLeOfConsecutiveRatioBoundsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAddInvLeOfConsecutiveRatioBoundsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAddInvLeOfConsecutiveRatioBounds
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAddInvLeOfConsecutiveRatioBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_add_inv_le_of_consecutiveRatio_bounds : ∀ (a : ℕ) (t c₁ c₂ : ℝ), 0 < t → 0 < c₁ → ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ r : Fin a → ℝ, (∀ i, 0 < r i) → (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) → c₁ ≤ ∏ i, r i → ∏ i, r i ≤ c₂ → ∀ ρ : ℝ, 1 ≤ ρ → (∀ i j : Fin a, (j : ℕ) = i + 1 → r i ≤ ρ * r j) → ∑ i, (r i + (r i)⁻¹) ≤ C * ρ ^ K := by sorry
