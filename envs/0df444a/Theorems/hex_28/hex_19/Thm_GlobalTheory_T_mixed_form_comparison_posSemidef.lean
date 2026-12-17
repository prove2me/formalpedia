-- Prove2me | Theorems.hex_28.hex_19.Thm_GlobalTheory_T_mixed_form_comparison_posSemidef
-- name    : GlobalTheory.T.mixed_form_comparison_posSemidef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:05:51.288608+00:00
-- url     : https://prove2.me/theorems/28198df2-c1e6-5315-b156-f72a0983af98
-- title:
--   T: mixed form comparison pos Semidef
-- statement:
--   The T construction uses the mixed form comparison pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedFormComparisonPosSemidefStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedFormComparisonPosSemidefStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef
import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_4d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidefStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mixed_form_comparison_posSemidef : ∀ (n : ℕ) (B B₀ : Matrix (Fin n) (Fin n) ℂ) (s r R κ C : ℝ), B.PosDef → B₀.PosDef → 1 ≤ r → r ≤ Real.sqrt R → 2 ≤ R → 0 ≤ C → 2 * C + 2 < κ → s ∈ Set.Icc (0 : ℝ) 1 → 1 - s ≤ (r / R) ^ κ → (((r ^ C : ℝ) : ℂ) • B₀ - B).PosSemidef → (((r ^ C : ℝ) : ℂ) • B - B₀).PosSemidef → ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • B - GlobalTheory.GradedNorm.mix s B₀ B).PosSemidef ∧ ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • GlobalTheory.GradedNorm.mix s B₀ B - B).PosSemidef ∧ ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • B - GlobalTheory.GradedNorm.mixDual s B₀ B).PosSemidef ∧ ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • GlobalTheory.GradedNorm.mixDual s B₀ B - B).PosSemidef := by sorry
