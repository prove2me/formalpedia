-- Prove2me | Theorems.hex_35.hex_2e.Thm_GlobalTheory_CompanionTheory_ModelS_LieAct_DR_smul
-- name    : GlobalTheory.CompanionTheory.ModelS.LieAct.DR_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:21:40.708774+00:00
-- url     : https://prove2.me/theorems/352e864d-50d1-51ce-baee-f4b5804046b3
-- title:
--   Lie Act: DR smul
-- statement:
--   The Lie Act construction uses the DR smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightDerivativeRealLieHom.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightDerivativeRealLieHom.lean#L37-L43

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_46.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeRealLieHom
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.LieAct
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.LieAct.DR_smul (r : ℝ) (X : Mat n) : DR ((r : ℂ) • X) = (r : ℂ) • DR X := by sorry
