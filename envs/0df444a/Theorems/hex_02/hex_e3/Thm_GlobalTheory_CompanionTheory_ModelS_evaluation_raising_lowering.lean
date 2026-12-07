-- Prove2me | Theorems.hex_02.hex_e3.Thm_GlobalTheory_CompanionTheory_ModelS_evaluation_raising_lowering
-- name    : GlobalTheory.CompanionTheory.ModelS.evaluation_raising_lowering
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:26:01.71168+00:00
-- url     : https://prove2.me/theorems/02e3f990-a579-5f17-82e4-bbcdebd9f3d2
-- title:
--   Model S: evaluation raising lowering
-- statement:
--   The Model S construction uses the evaluation raising lowering property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealModelExists.lean#L173-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealModelExists.lean#L173-L189

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_0f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeRealLieHomStatement
import Definitions.hex_eb.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativePreservesEquivariantStatement
import Definitions.hex_d2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeLowerBlockAtOneStatement
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionSmoothStatement
import Definitions.hex_aa.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOneStatement
import Definitions.hex_fc.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionParabolicEquivariantStatement
import Definitions.hex_7e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionDerivativeAtOneStatement
import Definitions.hex_09.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeightStatement
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKFiniteStatement
import Definitions.hex_e9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaParabolicUnitaryStatement
import Definitions.hex_16.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHaarUnitaryGroupStatement
import Definitions.hex_83.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRightDerivativeEqZeroStatement
import Definitions.hex_0f.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KActionSkewAdjointL2Statement
import Definitions.hex_36.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2InnerProductHermitianFormStatement
import Definitions.hex_46.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOnUnitaryOfVanishAtOneStatement
import Definitions.hex_50.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsKFiniteSubmoduleContainingStatement
import Definitions.hex_4c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterActsByScalarOnCyclicStatement
import Definitions.hex_4a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantEvalLowestStatement
import Definitions.hex_f6.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantCommuteGeneratorStatement
import Definitions.hex_11.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantCommuteOfCommuteStatement
import Definitions.hex_4f.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValuePermInvariantStatement
import Definitions.hex_17.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermShiftedWeightEqInfCharStatement
import Definitions.hex_cd.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightMemConeStatement
import Definitions.hex_fc.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealModelExists
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.evaluation_raising_lowering (lev : Fin n → ℕ) (f h : SmF n) (hf : f ∈ Eqv lev f.1) (h1 : f.1 1 = 1) (hh : h ∈ Eqv lev f.1)
    (a b : Fin n) (hab : lev b ≤ lev a) :
    (e1 DR a b h).1 1 = (e1 DR a b f).1 1 * h.1 1 ∧ (f1 DR a b h).1 1 = (f1 DR a b f).1 1 * h.1 1 := by sorry
