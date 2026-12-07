-- Prove2me | Theorems.hex_34.hex_6a.Thm_P2M_GlobalTheory_CompanionTheory_HermPoisson_halfTr_neg__8c0c0ffc59ed
-- name    : P2M_GlobalTheory_CompanionTheory_HermPoisson_halfTr_neg__8c0c0ffc59ed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:50:08.774583+00:00
-- url     : https://prove2.me/theorems/346a300e-ac0c-53f0-b73a-d7e5926c4017
-- title:
--   P2 M Global Theory Companion Theory Herm Poisson half Tr neg  8c0c0ffc59ed: P2 M Global Theory Companion Theory Herm Poisson half Tr neg  8c0c0ffc59ed
-- statement:
--   The P2 M Global Theory Companion Theory Herm Poisson half Tr neg  8c0c0ffc59ed construction uses the P2 M Global Theory Companion Theory Herm Poisson half Tr neg  8c0c0ffc59ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousHalfTr.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousHalfTr.lean#L78-L79

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_d7.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralEqTsumFd
import Definitions.hex_dd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqZeroOfFourierCoefficientsVanish
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermPoisson
variable {D : D7} {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_HermPoisson_halfTr_neg__8c0c0ffc59ed (a : AE D) : halfTr (-a) = -halfTr a := by sorry

alias «GlobalTheory».«CompanionTheory».«HermPoisson».«halfTr_neg'» := P2M_GlobalTheory_CompanionTheory_HermPoisson_halfTr_neg__8c0c0ffc59ed
