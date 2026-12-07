-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.integrable_zetaIntegrand_coeff_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:20.728469+00:00
-- url     : https://prove2.me/submissions/6c42793b-3e3c-49e0-857e-d4055c1343be

import Mathlib
import Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Theorems.hex_d5.hex_a4.Thm_GroundTheory_Automorphic_GJStandardL_adelicMatrixFourier_four
import Theorems.hex_12.hex_7e.Thm_GroundTheory_Automorphic_GJGlobal_globalZeta_entire_functionalEquation
import Theorems.hex_a9.hex_ff.Thm_GroundTheory_Automorphic_GJMatrix_adelicMatrixFourier_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (hn : 2 ≤ n) (μ : Measure (Reduction.normOneGL K n))
    [μ.IsHaarMeasure] (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]
    {φ₁ φ₂ : AdelicGLn.AdelicGL K n → ℂ} (h₁ : φ₁ ∈ AutomorphicForm.cuspForms K n)
    (h₂ : φ₂ ∈ AutomorphicForm.cuspForms K n)
    (hA : ∀ (t : {r : ℝ // 0 < r}) (x : AdelicGLn.AdelicGL K n),
      φ₁ (Reduction.centralSection K n t * x) = φ₁ x) :
    ∀ Ψ ∈ GJMatrix.matrixSchwartzBruhat K n, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      Integrable (GJGlobal.zetaIntegrand Ψ (fun g ↦ GJGlobal.matrixCoeff μ φ₁ φ₂ g⁻¹) s) ν := by
  intro Ψ hΨ
  have h3 := GJMatrix.adelicMatrixFourier_mem (GJMatrix.adelicMatrixFourier_mem
    (GJMatrix.adelicMatrixFourier_mem hΨ))
  obtain ⟨σ₀, Λ, Λ', _, _, _, hZ', _⟩ := GJGlobal.globalZeta_entire_functionalEquation hn μ ν h₁ h₂ hA h3
  refine ⟨σ₀, fun s hs ↦ ?_⟩
  have := (hZ' s hs).1
  rwa [adelicMatrixFourier_four hΨ] at this
end GroundTheory.Automorphic.GJStandardL
