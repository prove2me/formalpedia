-- Prove2me | Theorems.hex_2d.hex_c7.Thm_UpperTheory_TP_liftAut
-- name    : UpperTheory.TP.liftAut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:39:16.80152+00:00
-- url     : https://prove2.me/theorems/2dc71f91-39d3-5d75-a97b-c89c91926dfb
-- title:
--   TP: lift Aut
-- statement:
--   The TP construction uses the lift Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/LiftAut.lean#L169-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/LiftAut.lean#L169-L229

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_67.hex_f1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapid
import Definitions.hex_68.hex_80.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_TendstoIndMul
import Definitions.hex_63.hex_76.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PolFin
import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
import Definitions.hex_d7.hex_2d.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsL
import Definitions.hex_da.hex_41.Def_Development_AutomorphicArithmetic_AdelicQuotients_WeilRepresentationSmoothVectors
import Definitions.hex_c1.hex_c5.Def_Development_AutomorphicArithmetic_AdelicQuotients_PolynomialDataStableFinitePlace
import Definitions.hex_0f.hex_66.Def_Development_AutomorphicArithmetic_AdelicQuotients_PolynomialDataStableInfinitePlace
import Definitions.hex_74.hex_59.Def_Development_AutomorphicArithmetic_AdelicQuotients_ThetaLiftContinuous
import Definitions.hex_b3.hex_43.Def_Development_AutomorphicArithmetic_AdelicQuotients_ThetaLiftLinear
import Definitions.hex_7d.hex_8e.Def_Development_AutomorphicArithmetic_AdelicQuotients_ThetaLiftEquivariant
import Definitions.hex_14.hex_6d.Def_Development_AutomorphicArithmetic_AdelicQuotients_PolynomialDataFiniteKType
import Definitions.hex_29.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_LiftAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.PRep Formalism.BasicNotions
open UpperTheory UpperTheory.TP

theorem UpperTheory.TP.liftAut :
    UpperTheory.TP.Tools → UpperTheory.TP.LiftAut := by sorry
