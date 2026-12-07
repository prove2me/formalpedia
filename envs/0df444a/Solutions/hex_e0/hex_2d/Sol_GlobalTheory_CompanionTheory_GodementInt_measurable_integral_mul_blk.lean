-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementInt.measurable_integral_mul_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:31.081375+00:00
-- url     : https://prove2.me/submissions/72e6d4ec-8419-4560-8474-80d8ffe19cb8

import Mathlib
import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
import Definitions.hex_d2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUnipotentFourierIntegral
import Theorems.hex_23.hex_63.Thm_GlobalTheory_CompanionTheory_GodementInt_continuous_mul_blk
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementInt
namespace GlobalTheory.CompanionTheory.GodementInt
theorem _root_.solution (Ψ : Ad3.LR.M23 → ℂ) (β : ℝ) (hΨ : Continuous Ψ) :
    Measurable (fun h : Ad3.LR.M22 =>
      ∫ x : Fin 2 → ℝ, Ψ (Matrix.of.symm (Matrix.of h * Ad3.LR.blk x)) * Ad3.psiR (-(β * x 1))) := by
  have hψ : Continuous (fun p : Ad3.LR.M22 × (Fin 2 → ℝ) => Ad3.psiR (-(β * p.2 1))) := by
    unfold Ad3.psiR
    fun_prop
  have hf : Continuous (fun p : Ad3.LR.M22 × (Fin 2 → ℝ) =>
      Ψ (Matrix.of.symm (Matrix.of p.1 * Ad3.LR.blk p.2)) * Ad3.psiR (-(β * p.2 1))) :=
    (hΨ.comp continuous_mul_blk).mul hψ
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
end GlobalTheory.CompanionTheory.GodementInt
