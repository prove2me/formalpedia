-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_contDiff_of_memSobolev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:33:12.752614+00:00
-- url     : https://prove2.me/submissions/b6e890e8-af3a-42d0-ac12-769fa2387eb9

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Theorems.hex_3b.hex_90.Thm_GroundTheory_Automorphic_Sobolev_eq_of_integral_smul_eq
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_f4.hex_e4.Thm_GroundTheory_Automorphic_Sobolev_sobolev_embedding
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
theorem _root_.solution {u : 𝓢'(E, ℂ)} (hu : ∀ t, MemSobolev t 2 u) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ ∀ φ : 𝓢(E, ℂ), u φ = ∫ x, φ x • g x := by
  have hk : ∀ k : ℕ, ∃ g : E → ℂ, ContDiff ℝ k g ∧ ∀ φ : 𝓢(E, ℂ), u φ = ∫ x, φ x • g x := by
    intro k
    obtain ⟨g, hg, -, hrep⟩ := sobolev_embedding k
      (s := k + (Module.finrank ℝ E : ℝ) / 2 + 1) (by linarith)
      (SobolevSpace.mk u (hu (k + (Module.finrank ℝ E : ℝ) / 2 + 1)))
    exact ⟨g, hg, fun φ ↦ by simpa using hrep φ⟩
  choose g hg hrep using hk
  refine ⟨g 0, contDiff_infty.2 fun k ↦ ?_, hrep 0⟩
  have : g k = g 0 := eq_of_integral_smul_eq ((hg k).continuous) ((hg 0).continuous)
    fun φ _ ↦ by rw [← hrep k, ← hrep 0]
  rw [← this]; exact hg k
end GroundTheory.Automorphic.Sobolev
