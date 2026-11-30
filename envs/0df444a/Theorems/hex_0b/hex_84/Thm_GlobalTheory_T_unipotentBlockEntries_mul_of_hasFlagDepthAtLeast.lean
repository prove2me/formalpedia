-- Prove2me | Theorems.hex_0b.hex_84.Thm_GlobalTheory_T_unipotentBlockEntries_mul_of_hasFlagDepthAtLeast
-- name    : GlobalTheory.T.unipotentBlockEntries_mul_of_hasFlagDepthAtLeast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:51:53.878146+00:00
-- url     : https://prove2.me/theorems/0b84d2a1-97b1-50c9-a125-41880b8dab24
-- title:
--   T: unipotent Block Entries mul of has Flag Depth At Least
-- statement:
--   The T construction uses the unipotent Block Entries mul of has Flag Depth At Least property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentBlockEntriesMulOfHasFlagDepthAtLeastStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentBlockEntriesMulOfHasFlagDepthAtLeastStatement.lean#L7-L8

import Mathlib
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentBlockEntriesMulOfHasFlagDepthAtLeast
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_3b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentBlockEntriesMulOfHasFlagDepthAtLeastStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotentBlockEntries_mul_of_hasFlagDepthAtLeast : ∀ (k r : ℕ) (g x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (d : ℕ), Dep k r d (g - 1) → Dep k r 1 (x - 1) → ∀ β : Bk r, degB r β ≤ d → cM k r β (Matrix.of.symm (g * x)) = cM k r β (Matrix.of.symm x) + cM k r β (Matrix.of.symm g) := by sorry
