-- Prove2me | Theorems.hex_3d.hex_ae.Thm_GlobalTheory_T_continuous_archimedean_smoothing
-- name    : GlobalTheory.T.continuous_archimedean_smoothing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:38:35.327496+00:00
-- url     : https://prove2.me/theorems/3daefaca-a40c-50fb-afe9-1a6166c19f24
-- title:
--   T: continuous archimedean smoothing
-- statement:
--   The T construction uses the continuous archimedean smoothing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousArchimedeanSmoothingStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousArchimedeanSmoothingStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c0.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousArchimedeanSmoothing
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_d1.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousArchimedeanSmoothingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_archimedean_smoothing : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [MeasurableSpace (archGroup K n)] [BorelSpace (archGroup K n)] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (β : archGroup K n → ℝ) (f : AdelicGLn.AdelicGL K n → ℂ), Ker ν β → Continuous f → Continuous (sm ν β f) := by sorry
