-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateC.measurable_cF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:24:23.790704+00:00
-- url     : https://prove2.me/submissions/f8caf944-25ed-4658-b8c7-ebf5e9e26cda

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Theorems.hex_8c.hex_6d.Thm_GlobalTheory_CompanionTheory_TateC_measurable_zpow
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3.K Ad3.K.LC Ad3.K.LC.C
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateC
namespace GlobalTheory.CompanionTheory.TateC
theorem _root_.solution (n : ℤ) (s : ℂ) : Measurable (cF n s) := by
  unfold cF
  have h1 : Measurable fun x : ℂ => x / (‖x‖ : ℂ) :=
    measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)
  exact ((measurable_zpow n).comp h1).mul
    ((Complex.measurable_ofReal.comp (measurable_norm.pow_const 2)).pow_const s)
end GlobalTheory.CompanionTheory.TateC
