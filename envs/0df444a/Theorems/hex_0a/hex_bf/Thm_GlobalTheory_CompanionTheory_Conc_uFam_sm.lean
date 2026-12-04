-- Prove2me | Theorems.hex_0a.hex_bf.Thm_GlobalTheory_CompanionTheory_Conc_uFam_sm
-- name    : GlobalTheory.CompanionTheory.Conc.uFam_sm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:52:50.658603+00:00
-- url     : https://prove2.me/theorems/0abf8795-e580-519a-b49d-ed7044e85865
-- title:
--   Conc: u Fam sm
-- statement:
--   The Conc construction uses the u Fam sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformFamilySmoothing.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformFamilySmoothing.lean#L29-L43

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_4f.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformFamilySmoothing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conc

theorem GlobalTheory.CompanionTheory.Conc.uFam_sm : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [MeasurableSpace (archGroup K n)]
    [BorelSpace (archGroup K n)] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (β : archGroup K n → ℝ)
    (ι : Type) (f : ι → AdelicGLn.AdelicGL K n → ℂ), Ker ν β → UFam f → UFam (fun i => sm ν β (f i)) := by sorry
