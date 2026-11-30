-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.norm_ofSchwartz_smulLeft_fourierMultiplier_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:46:38.362497+00:00
-- url     : https://prove2.me/submissions/d084493e-da17-489d-a650-57cab8054ad6

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_23.hex_ab.Thm_GroundTheory_Automorphic_Sobolev_lintegral_mul_le_eLpNorm_mul
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_a2.hex_77.Thm_GroundTheory_Automorphic_Sobolev_eLpNorm_weight_fourier_lt_top
import Theorems.hex_de.hex_7c.Thm_GroundTheory_Automorphic_Sobolev_fourier_smulLeftCLM_apply
import Theorems.hex_3b.hex_4b.Thm_GroundTheory_Automorphic_Sobolev_measurable_weight_mul_fourier
import Theorems.hex_0e.hex_59.Thm_GroundTheory_Automorphic_Sobolev_norm_ofSchwartz_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (χ : 𝓢(E, ℂ)) {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (t : ℝ) (hA : MemLp (weight t : E → ℂ) 2 volume)
    (hB : MemLp (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume) (φ : 𝓢(E, ℂ)) :
    ‖SobolevSpace.ofSchwartz t (SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ)
        (SchwartzMap.fourierMultiplierCLM ℂ g φ))‖ ≤
      ((∫ x, ‖χ x‖) * (eLpNorm (weight t : E → ℂ) 2 volume).toReal *
        (eLpNorm (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume).toReal) * ‖SobolevSpace.ofSchwartz t φ‖ := by
  set ψ := SchwartzMap.fourierMultiplierCLM ℂ g φ
  have hψ : ∀ η, (𝓕 ψ : 𝓢(E, ℂ)) η = (g η * weight (-t) η) * (weight t η * (𝓕 φ : 𝓢(E, ℂ)) η) := by
    intro η
    rw [show ψ = SchwartzMap.fourierMultiplierCLM ℂ g φ from rfl,
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
    have : weight (-t) η * weight t η = 1 := by
      rw [weight_mul_weight, neg_add_cancel]; simp [weight]
    calc g η * (𝓕 φ : 𝓢(E, ℂ)) η = g η * (weight (-t) η * weight t η) * (𝓕 φ : 𝓢(E, ℂ)) η := by
          rw [this, mul_one]
      _ = _ := by ring
  set Cst : ℝ≥0∞ := ENNReal.ofReal (∫ x, ‖χ x‖) * eLpNorm (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume *
    eLpNorm (fun ξ ↦ weight t ξ * (𝓕 φ : 𝓢(E, ℂ)) ξ) 2 volume
  have hCst : Cst ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.eLpNorm_ne_top)
    (eLpNorm_weight_fourier_lt_top t φ).ne
  have hpt : ∀ ξ, ‖weight t ξ * (𝓕 (SchwartzMap.smulLeftCLM ℂ (χ : E → ℂ) ψ) : 𝓢(E, ℂ)) ξ‖ₑ ≤
      ‖(Cst.toReal : ℂ) * weight t ξ‖ₑ := by
    intro ξ
    rw [enorm_mul, enorm_mul, fourier_smulLeftCLM_apply, ← ofReal_norm (Cst.toReal : ℂ),
      Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCst,
      mul_comm Cst]
    gcongr
    calc ‖∫ η, (𝓕 χ : 𝓢(E, ℂ)) (ξ - η) * (𝓕 ψ : 𝓢(E, ℂ)) η‖ₑ
        ≤ ∫⁻ η, ‖(𝓕 χ : 𝓢(E, ℂ)) (ξ - η) * (𝓕 ψ : 𝓢(E, ℂ)) η‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ η, ENNReal.ofReal (∫ x, ‖χ x‖) * (‖g η * weight (-t) η‖ₑ *
            ‖weight t η * (𝓕 φ : 𝓢(E, ℂ)) η‖ₑ) := by
          refine lintegral_mono fun η ↦ ?_
          rw [enorm_mul, hψ, enorm_mul]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_fourier_le_integral χ _)
      _ = ENNReal.ofReal (∫ x, ‖χ x‖) * ∫⁻ η, ‖g η * weight (-t) η‖ₑ *
            ‖weight t η * (𝓕 φ : 𝓢(E, ℂ)) η‖ₑ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (∫ x, ‖χ x‖) * (eLpNorm (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume *
            eLpNorm (fun ξ ↦ weight t ξ * (𝓕 φ : 𝓢(E, ℂ)) ξ) 2 volume) := by
          gcongr
          exact lintegral_mul_le_eLpNorm_mul _ _ hB.1.enorm
            (measurable_weight_mul_fourier t φ).enorm.aemeasurable
      _ = Cst := by rw [← mul_assoc]
  have hle := eLpNorm_mono_enorm hpt (p := 2) (μ := (volume : Measure E))
  rw [show (fun ξ ↦ (Cst.toReal : ℂ) * weight t ξ) = (Cst.toReal : ℂ) • (weight t : E → ℂ) from rfl,
    eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hCst] at hle
  rw [norm_ofSchwartz_eq, norm_ofSchwartz_eq]
  calc _ ≤ (Cst * eLpNorm (weight t : E → ℂ) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hCst hA.eLpNorm_ne_top) hle
    _ = _ := by
        simp only [Cst, ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun x ↦ norm_nonneg _)]
        ring
end GroundTheory.Automorphic.Sobolev
