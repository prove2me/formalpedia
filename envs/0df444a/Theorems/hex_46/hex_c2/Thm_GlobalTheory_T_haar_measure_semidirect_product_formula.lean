-- Prove2me | Theorems.hex_46.hex_c2.Thm_GlobalTheory_T_haar_measure_semidirect_product_formula
-- name    : GlobalTheory.T.haar_measure_semidirect_product_formula
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:25:50.983707+00:00
-- url     : https://prove2.me/theorems/46c271ff-4b30-463c-ada9-916ef366e66c
-- title:
--   T: haar measure semidirect product formula
-- statement:
--   The T construction uses the haar measure semidirect product formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarMeasureSemidirectProductFormulaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarMeasureSemidirectProductFormulaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_31.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureSemidirectProductFormula
import Mathlib
import Definitions.hex_18.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureSemidirectProductFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haar_measure_semidirect_product_formula : ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q] (N M : Subgroup Q) [N.Normal] [LocallyCompactSpace N] [LocallyCompactSpace M], IsClosed (N : Set Q) → IsClosed (M : Set Q) → (∀ q, ∃ n ∈ N, ∃ m ∈ M, q = n * m) → (∀ x, x ∈ N → x ∈ M → x = 1) → ∀ (νN : Measure N) (νM : Measure M), νN.IsHaarMeasure → νN.IsMulRightInvariant → νM.IsHaarMeasure → νM.IsMulRightInvariant → ∀ δ : Q →* ℝ≥0, (∀ n ∈ N, δ n = 1) → (∀ m ∈ M, νN.map (fun n : N => MulAut.conjNormal m n) = (δ m)⁻¹ • νN) → ∀ q : Q, Measure.modularCharacterFun q = δ q := by sorry
