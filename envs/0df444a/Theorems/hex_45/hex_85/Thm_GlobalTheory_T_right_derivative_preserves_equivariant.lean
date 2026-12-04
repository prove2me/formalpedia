-- Prove2me | Theorems.hex_45.hex_85.Thm_GlobalTheory_T_right_derivative_preserves_equivariant
-- name    : GlobalTheory.T.right_derivative_preserves_equivariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:24:06.359729+00:00
-- url     : https://prove2.me/theorems/4585ab63-f8d3-5239-8943-90ebdbac55b0
-- title:
--   T: right derivative preserves equivariant
-- statement:
--   The T construction uses the right derivative preserves equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightDerivativePreservesEquivariantStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightDerivativePreservesEquivariantStatement.lean#L12-L13

import Mathlib
import Definitions.hex_fc.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativePreservesEquivariant
import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_eb.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativePreservesEquivariantStatement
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

theorem GlobalTheory.T.right_derivative_preserves_equivariant : ∀ (n : ℕ) (lev : Fin n → ℕ) (φ : Mat n → ℂ) (X : Mat n) (h : GlobalTheory.CompanionTheory.ModelS.SmF n), h ∈ GlobalTheory.CompanionTheory.ModelS.Eqv lev φ → GlobalTheory.CompanionTheory.ModelS.DR X h ∈ GlobalTheory.CompanionTheory.ModelS.Eqv lev φ := by sorry
