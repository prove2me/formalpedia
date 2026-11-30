-- Prove2me | Theorems.hex_0b.hex_e5.Thm_GlobalTheory_T_exists_le_of_continuous_of_spanning_periods
-- name    : GlobalTheory.T.exists_le_of_continuous_of_spanning_periods
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:29:51.306666+00:00
-- url     : https://prove2.me/theorems/0be57e93-cf85-5c1e-a86c-dac825b991f6
-- title:
--   T: exists le of continuous of spanning periods
-- statement:
--   The T construction uses the exists le of continuous of spanning periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/BddAboveOfSpanningPeriodsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/BddAboveOfSpanningPeriodsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_0e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BddAboveOfSpanningPeriods
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_fd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BddAboveOfSpanningPeriodsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_le_of_continuous_of_spanning_periods : ∀ (R : Type) [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] (g : R → ℝ), Continuous g → ∀ S : Set R, Submodule.span ℝ S = ⊤ → (∀ s ∈ S, ∃ N : ℕ, 0 < N ∧ ∀ x, g (x + (N : ℝ) • s) = g x) → ∃ C : ℝ, ∀ x, g x ≤ C := by sorry
