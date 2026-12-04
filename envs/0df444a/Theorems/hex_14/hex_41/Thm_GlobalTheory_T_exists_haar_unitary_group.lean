-- Prove2me | Theorems.hex_14.hex_41.Thm_GlobalTheory_T_exists_haar_unitary_group
-- name    : GlobalTheory.T.exists_haar_unitary_group
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:25:41.675574+00:00
-- url     : https://prove2.me/theorems/14412daa-68ee-5e4e-af35-f66a3c53c987
-- title:
--   T: exists haar unitary group
-- statement:
--   The T construction uses the exists haar unitary group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsHaarUnitaryGroupStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsHaarUnitaryGroupStatement.lean#L12-L13

import Mathlib
import Definitions.hex_1a.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHaarUnitaryGroup
import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_16.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHaarUnitaryGroupStatement
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_haar_unitary_group : ∀ (n : ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ)] [BorelSpace (Matrix.unitaryGroup (Fin n) ℂ)], ∃ κ : Measure (Matrix.unitaryGroup (Fin n) ℂ), IsFiniteMeasure κ ∧ κ.IsMulRightInvariant ∧ κ.IsOpenPosMeasure := by sorry
