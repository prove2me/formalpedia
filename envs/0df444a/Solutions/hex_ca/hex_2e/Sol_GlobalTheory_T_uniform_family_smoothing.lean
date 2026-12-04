-- Prove2me | solution 1 for GlobalTheory.T.uniform_family_smoothing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:52:50.902609+00:00
-- url     : https://prove2.me/submissions/c9565d3f-08f0-4cbf-8882-8aea65c222ea

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformFamilySmoothing
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_98.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformFamilySmoothingStatement
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_CompanionTheory_Conc_uFam_sm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [MeasurableSpace (archGroup K n)] [BorelSpace (archGroup K n)] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (β : archGroup K n → ℝ) (ι : Type) (f : ι → AdelicGLn.AdelicGL K n → ℂ), Ker ν β → UFam f → UFam (fun i => sm ν β (f i)) := by
  first | exact @GlobalTheory.CompanionTheory.Conc.uFam_sm | exact GlobalTheory.CompanionTheory.Conc.uFam_sm | (intros; apply GlobalTheory.CompanionTheory.Conc.uFam_sm <;> assumption)
end _root_.GlobalTheory.T
