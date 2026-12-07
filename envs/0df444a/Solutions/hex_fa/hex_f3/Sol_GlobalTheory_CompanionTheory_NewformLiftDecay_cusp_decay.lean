-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.cusp_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:17:16.448462+00:00
-- url     : https://prove2.me/submissions/d52e97c6-aede-474e-8477-12bba0b61ec4

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
import Theorems.hex_00.hex_51.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_archLift_translate
import Theorems.hex_91.hex_01.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_real_decay
import Theorems.hex_d8.hex_12.Thm_GroundTheory_Automorphic_GL2Classical_det_toReal
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
open ConjAct Pointwise
namespace GlobalTheory.CompanionTheory.NewformLiftDecay
theorem _root_.solution (k : ℤ) (N : ℕ) [NeZero N] (f : CuspForm (CongruenceSubgroup.Gamma1 N) k) (γ : GL (Fin 2) ℚ)
    (hγ : 0 < (γ.det.val : ℚ)) (M : ℕ) :
    ∃ C : ℝ, ∀ z : UpperHalfPlane, 1 ≤ z.im →
      ‖archLift k (f : UpperHalfPlane → ℂ) (toReal γ * borelGL z)‖ ≤ C * (z.im⁻¹) ^ M := by
  have hD : 0 < (toReal γ).det.val := by
    rw [det_toReal]; exact_mod_cast hγ
  haveI hA : (ConjAct.toConjAct (toReal γ)⁻¹ • (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
    have h := Subgroup.IsArithmetic.conj (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) γ⁻¹
    have e : (γ⁻¹).map (Rat.castHom ℝ) = (toReal γ)⁻¹ := map_inv toReal γ
    rwa [e] at h
  obtain ⟨c, hc, hO⟩ := ModularFormClass.exp_decay_atImInfty' (CuspForm.translate f (toReal γ))
    (CuspFormClass.zero_at_infty (CuspForm.translate f (toReal γ)))
  obtain ⟨C₁, hC₁⟩ := CuspFormClass.exists_bound (CuspForm.translate f (toReal γ))
  obtain ⟨C, hC⟩ := real_decay hc hO hC₁ M
  have hDs : 0 < Real.sqrt (toReal γ).det.val := Real.sqrt_pos.2 hD
  refine ⟨Real.sqrt (toReal γ).det.val ^ k * (toReal γ).det.val ^ (1 - k) * C, fun z hz => ?_⟩
  have hF : (CuspForm.translate f (toReal γ) : UpperHalfPlane → ℂ) = (f : UpperHalfPlane → ℂ) ∣[k] toReal γ := rfl
  rw [archLift_translate k _ _ hD z, norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hD.le, Real.sqrt_mul hD.le, mul_zpow, ← hF]
  have h := hC z hz
  have hq : 0 < Real.sqrt (toReal γ).det.val ^ k * (toReal γ).det.val ^ (1 - k) :=
    mul_pos (zpow_pos hDs _) (zpow_pos hD _)
  calc _ = (Real.sqrt (toReal γ).det.val ^ k * (toReal γ).det.val ^ (1 - k)) *
        (Real.sqrt z.im ^ k * ‖(CuspForm.translate f (toReal γ)) z‖) := by ring
    _ ≤ _ := by rw [mul_assoc (_ * _) C]; exact mul_le_mul_of_nonneg_left h hq.le
end GlobalTheory.CompanionTheory.NewformLiftDecay
