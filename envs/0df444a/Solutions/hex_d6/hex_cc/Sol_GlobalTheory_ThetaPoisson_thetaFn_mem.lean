-- Prove2me | solution 1 for GlobalTheory.ThetaPoisson.thetaFn_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:34:05.286668+00:00
-- url     : https://prove2.me/submissions/7ce1a0f7-354f-4050-a18e-10576b5b296f

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Theorems.hex_53.hex_b1.Thm_GlobalTheory_ThetaPoisson_thetaFn_eq
import Theorems.hex_f0.hex_48.Thm_GroundTheory_Automorphic_GJMatrix_finiteTensor_mem
import Theorems.hex_41.hex_80.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_mem
import Theorems.hex_a9.hex_48.Thm_GroundTheory_Global_cosetIndicator_mem_finiteSchwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaPoisson
open NumberField MeasureTheory Matrix GroundTheory.Global GroundTheory.Automorphic.GJMatrix GlobalTheory.CuspRep
open GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing nonZeroDivisors SchwartzMap FourierTransform ContDiff Classical ENNReal
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
variable (n : ℕ)
variable {E n}
namespace GlobalTheory.ThetaPoisson
theorem _root_.solution (f : 𝓢(Fin n → Cinf E, ℂ)) (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (η : Fin n → Af E) :
    thetaFn f J η ∈ schwartzBruhatPi E (Fin n) := by
  rw [thetaFn_eq]
  exact schwartzBruhatTensorPi_mem _ (finiteTensor_mem fun i => cosetIndicator_mem_finiteSchwartzBruhat J (η i))
end GlobalTheory.ThetaPoisson
