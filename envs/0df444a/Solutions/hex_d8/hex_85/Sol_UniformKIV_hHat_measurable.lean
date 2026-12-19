-- Prove2me | solution 1 for UniformKIV.hHat_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:57:31.859571+00:00
-- url     : https://prove2.me/submissions/ca6873f6-a413-4cb5-b9b2-1319448b8219

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator

open scoped InnerProductSpace
open MeasureTheory UniformKIV

namespace UniformKIV.HM

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma isUnit_add_smul (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {c : ℝ} (hc : 0 < c) :
    IsUnit (A + c • (1 : E →L[ℝ] E)) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := c.toNNReal)
    (Real.toNNReal_pos.2 hc) ?_
  intro x
  have h1 : ⟪(A + c • (1 : E →L[ℝ] E)) x, x⟫_ℝ = ⟪A x, x⟫_ℝ + c * ‖x‖ ^ 2 := by
    simp [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  rw [h1, Real.norm_eq_abs, abs_of_nonneg (by have := hpos x; positivity)]
  rw [Real.coe_toNNReal _ hc.le]
  nlinarith [hpos x]

lemma inverse_apply_cancel {A : E →L[ℝ] E} (hu : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  have : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel A hu
  simpa using congrArg (fun F : E →L[ℝ] E => F x) this

lemma inverse_pos (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {c : ℝ} (hc : 0 < c) (a : E) :
    0 ≤ ⟪Ring.inverse (A + c • (1 : E →L[ℝ] E)) a, a⟫_ℝ := by
  have hu := isUnit_add_smul A hpos hc
  have ha := inverse_apply_cancel hu a
  set a' := Ring.inverse (A + c • (1 : E →L[ℝ] E)) a
  conv_rhs => rw [← ha]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right]
  have h1 := hpos a'
  rw [real_inner_comm] at h1
  have h2 : 0 ≤ ⟪a', a'⟫_ℝ := real_inner_self_nonneg
  positivity

lemma inverse_continuousAt {A : E →L[ℝ] E} (hu : IsUnit A) :
    ContinuousAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) A := by
  obtain ⟨u, rfl⟩ := hu
  exact NormedRing.inverse_continuousAt u

end General

variable {Hx Hz : Type*}
  [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx] [MeasurableSpace Hx]
  [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz] [MeasurableSpace Hz]

/-- The model with identity feature maps; the estimator of any model factors through it. -/
noncomputable def idModel : KIVModel Hz Hx Hx Hz := ⟨id, id, 0, 0⟩

variable (n : ℕ)

lemma Sz_pos (w : Fin n → Hz × Hx × ℝ) (a : Hz) :
    0 ≤ ⟪SzHat (idModel (Hx := Hx) (Hz := Hz)) n w a, a⟫_ℝ := by
  have : ⟪SzHat (idModel (Hx := Hx) (Hz := Hz)) n w a, a⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i, ⟪(w i).1, a⟫_ℝ * ⟪(w i).1, a⟫_ℝ := by
    simp [SzHat, Szi, outer, idModel, sum_inner, inner_smul_left, real_inner_comm]
  rw [this]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

lemma continuous_SzHat :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => SzHat (idModel (Hx := Hx) (Hz := Hz)) n w) := by
  unfold SzHat Szi outer idModel; fun_prop

lemma continuous_SHat :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => SHat (idModel (Hx := Hx) (Hz := Hz)) n w) := by
  unfold SHat Si outer idModel; fun_prop

lemma continuous_EnYphi :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => EnYphi (idModel (Hx := Hx) (Hz := Hz)) n w) := by
  unfold EnYphi idModel; fun_prop

lemma continuous_SHatStar :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => SHatStar (idModel (Hx := Hx) (Hz := Hz)) n w) := by
  unfold SHatStar
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Hx) (F := Hz)).continuous.comp
    (continuous_SHat n)

variable {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
include hμ

lemma continuous_RzHat :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => RzHat (idModel (Hx := Hx) (Hz := Hz)) n w μ) := by
  unfold RzHat
  refine continuous_iff_continuousAt.2 fun w => ?_
  exact ContinuousAt.comp (g := Ring.inverse)
    (inverse_continuousAt (isUnit_add_smul _ (Sz_pos n w) hμ))
    (((continuous_SzHat n).add continuous_const).continuousAt)

lemma Tmu_pos (w : Fin n → Hz × Hx × ℝ) (a : Hx) :
    0 ≤ ⟪TmuHat (idModel (Hx := Hx) (Hz := Hz)) n w μ a, a⟫_ℝ := by
  simp only [TmuHat, SHatStar, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]
  exact inverse_pos _ (Sz_pos n w) hμ _

lemma continuous_TmuHat :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => TmuHat (idModel (Hx := Hx) (Hz := Hz)) n w μ) := by
  unfold TmuHat
  exact (continuous_SHatStar n).clm_comp ((continuous_RzHat n hμ).clm_comp (continuous_SHat n))

include hlam

lemma continuous_TmlHatInv :
    Continuous (fun w : Fin n → Hz × Hx × ℝ =>
      TmlHatInv (idModel (Hx := Hx) (Hz := Hz)) n w μ lam) := by
  unfold TmlHatInv
  refine continuous_iff_continuousAt.2 fun w => ?_
  exact ContinuousAt.comp (g := Ring.inverse)
    (inverse_continuousAt (isUnit_add_smul _ (Tmu_pos n hμ w) hlam))
    (((continuous_TmuHat n hμ).add continuous_const).continuousAt)

lemma continuous_hHat :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => hHat (idModel (Hx := Hx) (Hz := Hz)) n w μ lam) := by
  unfold hHat
  exact (continuous_TmlHatInv n hμ hlam).clm_apply ((continuous_SHatStar n).clm_apply
    ((continuous_RzHat n hμ).clm_apply (continuous_EnYphi n)))

end UniformKIV.HM

open UniformKIV.HM in
theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (hψ : Measurable M.ψ) (hϕ : Measurable M.ϕ) (n : ℕ)
    (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) :
    Measurable (fun D : Fin n → 𝒵 × 𝒳 × ℝ => hHat M n D μ lam) := by
  have hfeat : Measurable (fun D : Fin n → 𝒵 × 𝒳 × ℝ =>
      fun i => (M.ϕ (D i).1, M.ψ (D i).2.1, (D i).2.2)) := by
    refine measurable_pi_lambda _ fun i => ?_
    have hi : Measurable (fun D : Fin n → 𝒵 × 𝒳 × ℝ => D i) := measurable_pi_apply i
    exact (hϕ.comp (measurable_fst.comp hi)).prodMk
      ((hψ.comp (measurable_fst.comp (measurable_snd.comp hi))).prodMk
        (measurable_snd.comp (measurable_snd.comp hi)))
  have h := (continuous_hHat (Hx := Hx) (Hz := Hz) n hμ hlam).measurable.comp hfeat
  exact h
