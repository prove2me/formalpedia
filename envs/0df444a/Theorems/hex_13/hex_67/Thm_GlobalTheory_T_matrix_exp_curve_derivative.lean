-- Prove2me | Theorems.hex_13.hex_67.Thm_GlobalTheory_T_matrix_exp_curve_derivative
-- name    : GlobalTheory.T.matrix_exp_curve_derivative
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:58:00.302335+00:00
-- url     : https://prove2.me/theorems/136726a7-ff86-566a-a33d-3facb48309d8
-- title:
--   T: matrix exp curve derivative
-- statement:
--   The T construction uses the matrix exp curve derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixExpCurveDerivativeStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixExpCurveDerivativeStatement.lean#L11-L12

import Mathlib
import Definitions.hex_5f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixExpCurveDerivative
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_a7.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixExpCurveDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matrix_exp_curve_derivative : ∀ (n : ℕ) (X : Mat n), Continuous (expC X) ∧ ∀ t : ℝ, HasDerivAt (fun s : ℝ => (expC X s).val) ((expC X t).val * X) t := by sorry
