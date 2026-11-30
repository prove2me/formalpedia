-- Prove2me | solution 1 for GlobalTheory.FrameIndep.volume_image_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:42:09.003565+00:00
-- url     : https://prove2.me/submissions/c75f118d-9093-4efd-a41c-db36d17ff2bd

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Theorems.hex_6b.hex_63.Thm_GlobalTheory_FrameIndep_det_adjoint_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.FrameIndep
theorem _root_.solution {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    (L : V ≃ₗ[ℝ] W) (σ : V →ₗ[ℝ] V) (τ : W →ₗ[ℝ] W) (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x)
    (h : ∀ x y, ⟪τ (L x), L y⟫_ℝ = ⟪σ x, y⟫_ℝ) (s : Set V) : volume (L '' s) = volume s := by
  let J : V ≃ₗᵢ[ℝ] W := (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ W) (finCongr L.finrank_eq)
  let A : V →ₗ[ℝ] V := J.symm.toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap
  let T : V →ₗ[ℝ] V := J.symm.toLinearEquiv.toLinearMap ∘ₗ τ ∘ₗ J.toLinearEquiv.toLinearMap
  have hA : LinearMap.adjoint A ∘ₗ T ∘ₗ A = σ := by
    ext x
    refine ext_inner_right ℝ fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, ← h]
    simp [A, T]
  have hT : T ∘ₗ T = LinearMap.id := by ext x; simp [T, hτ]
  have hS : σ ∘ₗ σ = LinearMap.id := by ext x; simp [hσ]
  have d1 := congrArg LinearMap.det hA
  have d2 := congrArg LinearMap.det hT
  have d3 := congrArg LinearMap.det hS
  simp only [LinearMap.det_comp, det_adjoint_eq, LinearMap.det_id] at d1 d2 d3
  have d4 : |LinearMap.det A| = 1 := by
    have e : LinearMap.det A ^ 4 = 1 := by
      rw [← d1] at d3
      linear_combination d3 - LinearMap.det A ^ 4 * d2
    have e2 : |LinearMap.det A| ^ 4 = 1 := by rw [← abs_pow, e, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by norm_num)).1 e2
  have e1 : L '' s = J.symm ⁻¹' (A '' s) := by
    ext w
    simp only [Set.mem_image, Set.mem_preimage, A]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    simp
  rw [e1]
  have := MeasurePreserving.measure_preimage_equiv (f := J.symm.toHomeomorph.toMeasurableEquiv)
    (J.symm.measurePreserving) (A '' s)
  refine this.trans ?_
  rw [Measure.addHaar_image_linearMap, d4]; simp
end GlobalTheory.FrameIndep
