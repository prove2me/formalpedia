-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.eqOn_of_integral_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:42:45.039607+00:00
-- url     : https://prove2.me/submissions/bb70d650-ea36-4ecb-ae81-3fc9a347e33a

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Theorems.hex_3b.hex_90.Thm_GroundTheory_Automorphic_Sobolev_eq_of_integral_smul_eq
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_1f.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_bump_eq_one
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_cd.hex_fb.Thm_GroundTheory_Automorphic_Sobolev_tsupport_bump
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
theorem _root_.solution {g h : E → ℂ} (hg : Continuous g) (hh : Continuous h) {V : Set E}
    (hV : IsOpen V) (H : ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x, φ x • g x = ∫ x, φ x • h x) : Set.EqOn g h V := by
  intro y hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV y hy
  have hr : 0 < ε / 4 := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝓢(E, ℂ), θ = bump y hr := ⟨_, rfl⟩
  have hθV : tsupport (θ : E → ℂ) ⊆ V := hθ ▸ (tsupport_bump y hr).trans fun x hx ↦
    hball (by rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith)
  have key : (fun x ↦ θ x * g x) = fun x ↦ θ x * h x := by
    refine eq_of_integral_smul_eq (θ.continuous.mul hg) (θ.continuous.mul hh) fun φ hφ ↦ ?_
    have h1 := H (SchwartzMap.smulLeftCLM ℂ (θ : E → ℂ) φ)
      (by
        rw [SchwartzMap.smulLeftCLM_apply θ.hasTemperateGrowth]
        exact HasCompactSupport.smul_left (f := (θ : E → ℂ)) hφ)
      (by
        rw [SchwartzMap.smulLeftCLM_apply θ.hasTemperateGrowth]
        exact (tsupport_smul_subset_left (θ : E → ℂ) (φ : E → ℂ)).trans hθV)
    simp only [SchwartzMap.smulLeftCLM_apply_apply θ.hasTemperateGrowth, smul_eq_mul] at h1
    simp only [smul_eq_mul]
    calc ∫ x, φ x * (θ x * g x) = ∫ x, θ x * φ x * g x := by congr 1; ext x; ring
      _ = ∫ x, θ x * φ x * h x := h1
      _ = ∫ x, φ x * (θ x * h x) := by congr 1; ext x; ring
  have := congrFun key y
  have hθy : θ y = 1 := by rw [hθ]; exact bump_eq_one y hr (Metric.mem_closedBall_self hr.le)
  simp only [hθy, one_mul] at this
  exact this
end GroundTheory.Automorphic.Sobolev
