-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:51:31.316816+00:00
-- url     : https://prove2.me/submissions/09a1ef75-7f6b-400d-896f-bb42868feb1e

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_7d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlanePropOfAllStrongApproxStatement
import Definitions.hex_4f.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmExtensionImaginaryGeneratorStatement
import Definitions.hex_6e.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApproxStatement
import Definitions.hex_5b.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlacesStatement
import Definitions.hex_0b.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlacesStatement
import Definitions.hex_2a.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMulStatement
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportClosureRegularTraceStatement
import Definitions.hex_0f.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjClosureStatement
import Definitions.hex_0c.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariantStatement
import Definitions.hex_2b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxHolds
import Theorems.hex_08.hex_52.Thm_GlobalTheory_CompanionTheory_PlaneSA_aniso
import Theorems.hex_4f.hex_5d.Thm_GlobalTheory_T_cm_extension_imaginary_generator
import Theorems.hex_fc.hex_19.Thm_GlobalTheory_T_plane_approx_of_quaternion_approx
import Theorems.hex_cf.hex_d9.Thm_GlobalTheory_T_plane_prop_of_all_strong_approx
import Theorems.hex_14.hex_3a.Thm_GlobalTheory_T_quaternion_isotropic_split_all_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution : Sa2.PropPlane := by
  refine GlobalTheory.T.plane_prop_of_all_strong_approx ?_
  intro F E _ _ _ _ _ σ hcm β hβ
  obtain ⟨d, hd, ξ, hξ, hσ⟩ := GlobalTheory.T.cm_extension_imaginary_generator σ hcm
  refine GlobalTheory.T.plane_approx_of_quaternion_approx σ hcm β hβ d hd ξ hξ hσ fun s hs => ?_
  by_cases hanis : ∀ x : Q d β F, qn x = 0 → x = 0
  · exact aniso d β hanis s hs
  · push Not at hanis
    obtain ⟨x, hx, hx0⟩ := hanis
    exact GlobalTheory.T.quaternion_isotropic_split_all_places d β hd hβ ⟨x, hx0, hx⟩ s
end GlobalTheory.CompanionTheory.PlaneSA
