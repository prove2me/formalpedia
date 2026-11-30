-- Prove2me | Theorems.hex_13.hex_23.Thm_GlobalTheory_CompanionTheory_CoefId_den_ne_zero
-- name    : GlobalTheory.CompanionTheory.CoefId.den_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:32:31.772649+00:00
-- url     : https://prove2.me/theorems/13233773-bcb9-47c5-bfa9-fd1b33c250db
-- title:
--   Coef Id: den ne zero
-- statement:
--   The Coef Id construction uses the den ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicWeightsCoefficient.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicWeightsCoefficient.lean#L36-L45

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_b4.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparisonStatement
import Definitions.hex_1c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylDenominatorProductStatement
import Definitions.hex_2e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VandermondeSquaresStatement
import Definitions.hex_52.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdPairSumsEqSumPowersetScoreStatement
import Definitions.hex_43.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreTZeroEqLevelCountStatement
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOneStatement
import Definitions.hex_63.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicWeightsCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.CoefId.den_ne_zero (t : Fin n → ℂ) (ht : Function.Injective t) :
    (Matrix.of fun i j : Fin n => t i ^ (n - 1 - (j : ℕ))).det ≠ 0 := by sorry
