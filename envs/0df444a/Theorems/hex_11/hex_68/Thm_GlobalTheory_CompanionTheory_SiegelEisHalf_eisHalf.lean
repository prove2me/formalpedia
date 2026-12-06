-- Prove2me | Theorems.hex_11.hex_68.Thm_GlobalTheory_CompanionTheory_SiegelEisHalf_eisHalf
-- name    : GlobalTheory.CompanionTheory.SiegelEisHalf.eisHalf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:30:39.834488+00:00
-- url     : https://prove2.me/theorems/116800d6-7ff9-5332-bf18-8db6e37ebf22
-- title:
--   Siegel Eis Half: eis Half
-- statement:
--   The Siegel Eis Half construction uses the eis Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinHalfHolds.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinHalfHolds.lean#L17-L48

import Mathlib
import Definitions.hex_01.hex_4d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_EisensteinGrowthForms_GrowForms
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_45.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesContinuationStatement
import Definitions.hex_a5.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinVerticalBoundStatement
import Definitions.hex_d7.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDerivFamily
import Definitions.hex_e1.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHalfHolds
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelEisHalf

theorem GlobalTheory.CompanionTheory.SiegelEisHalf.eisHalf : EisHalf := by sorry
