-- Prove2me | Theorems.hex_0c.hex_d4.Thm_GlobalTheory_GradedNorm_Comparable_graded_log_bound
-- name    : GlobalTheory.GradedNorm.Comparable.graded_log_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:11:19.502634+00:00
-- url     : https://prove2.me/theorems/0cd4e443-783f-5d4e-852c-09c469da21c7
-- title:
--   Comparable: graded log bound
-- statement:
--   The Comparable construction uses the graded log bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGradedNormLeOfComparable.lean#L42-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGradedNormLeOfComparable.lean#L42-L70

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.GradedNorm GlobalTheory.GradedNorm.Comparable
open Matrix ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.GradedNorm.Comparable.graded_log_bound : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℝ), 1 ≤ m → A.PosDef → B.PosDef →
    (((m : ℂ) • B) - A).PosSemidef → (((m : ℂ) • A) - B).PosSemidef → ∀ i : Fin n,
    |Real.log (GlobalTheory.GradedNorm.grSq A i) - Real.log (GlobalTheory.GradedNorm.grSq B i)| ≤ 2 * n * Real.log m := by sorry
