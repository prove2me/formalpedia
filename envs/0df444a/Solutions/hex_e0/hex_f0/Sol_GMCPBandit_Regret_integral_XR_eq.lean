-- Prove2me | solution 1 for GMCPBandit.Regret.integral_XR_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:13:00.621166+00:00
-- url     : https://prove2.me/submissions/f2ae2169-f9e0-4d56-a9e7-a9f4b66f0ebf

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

lemma glm_sfinite {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) :
    SFinite ν := by
  set f : ℝ → ENNReal := fun r => ENNReal.ofReal (g r 0) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (hglm.measurable_g.comp (measurable_id.prodMk measurable_const))
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hne0 : ∀ᵐ r ∂ν, f r ≠ 0 := hae.mono fun r hr => by
    simp only [hf, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hglm.pos r hr 0
  have hneT : ∀ᵐ r ∂ν, f r ≠ ⊤ := Filter.Eventually.of_forall fun r => ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure (ν.withDensity f) :=
    isFiniteMeasure_withDensity_ofReal (hglm.integrable 0).2
  have hsig : SigmaFinite ((ν.withDensity f).withDensity (fun r => (f r)⁻¹)) := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    have : ∀ᵐ r ∂(ν.withDensity f), f r ≠ 0 := (withDensity_absolutelyContinuous ν f).ae_le hne0
    exact this.mono fun r hr => ENNReal.inv_ne_top.mpr hr
  rw [withDensity_inv_same hfm hne0 hneT] at hsig
  infer_instance

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ) (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (t : ℕ) (ht : 1 ≤ t) (k : Fin K) (h : (Fin d → ℝ) × ℝ → ℝ) (hh : Measurable h) (M : ℝ)
    (hM : ∀ p, |h p| ≤ M) :
    ∫ ω, h (X t ω, R t ω k) ∂P = ∫ x, (∫ r, h (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX := by
  have := glm_sfinite hglm
  set f : (Fin d → ℝ) → ℝ → ENNReal := fun x r => ENNReal.ofReal (g r (x ⬝ᵥ β k)) with hfdef
  have hgm : Measurable (fun p : (Fin d → ℝ) × ℝ => g p.2 (p.1 ⬝ᵥ β k)) := by
    have := hglm.measurable_g.comp
      (measurable_snd.prodMk ((continuous_fst.dotProduct (continuous_const (y := β k))).measurable))
    exact this
  have hfm : Measurable (Function.uncurry f) := ENNReal.measurable_ofReal.comp hgm
  set κ : Kernel (Fin d → ℝ) ℝ := (Kernel.const (Fin d → ℝ) ν).withDensity f with hκ
  have hκs : IsSFiniteKernel κ := ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
  have hκapp : ∀ x, κ x = ν.withDensity (f x) := by
    intro x; rw [hκ, Kernel.withDensity_apply _ hfm, Kernel.const_apply]
  have : IsProbabilityMeasure PX := by
    rw [← hprim.law_X t ht]; exact Measure.isProbabilityMeasure_map (hprim.measurable_X t ht).aemeasurable
  have hXR : Measurable (fun ω => (X t ω, R t ω k)) :=
    (hprim.measurable_X t ht).prodMk ((measurable_pi_apply k).comp (hprim.measurable_R t ht))
  have hrect : ∀ s ∈ Set.image2 (· ×ˢ ·) {s : Set (Fin d → ℝ) | MeasurableSet s}
      {u : Set ℝ | MeasurableSet u}, P.map (fun ω => (X t ω, R t ω k)) s = (PX ⊗ₘ κ) s := by
    rintro _ ⟨s, hs, u, hu, rfl⟩
    have hs : MeasurableSet s := hs
    have hu : MeasurableSet u := hu
    rw [Measure.map_apply hXR (hs.prod hu), Measure.compProd_apply_prod hs hu]
    have : (fun ω => (X t ω, R t ω k)) ⁻¹' (s ×ˢ u) = {ω | X t ω ∈ s ∧ R t ω k ∈ u} := by
      ext ω; simp
    rw [this, hprim.law_XR t ht k s u hs hu]
    refine setLIntegral_congr_fun hs (fun x _ => ?_)
    rw [hκapp, withDensity_apply _ hu]
  have hlaw : P.map (fun ω => (X t ω, R t ω k)) = PX ⊗ₘ κ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod hrect ?_
    have := hrect (Set.univ ×ˢ Set.univ) ⟨_, (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Fin d → ℝ))), _,
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)), rfl⟩
    simpa using this
  have hint : Integrable h (PX ⊗ₘ κ) := by
    rw [← hlaw]
    have : IsProbabilityMeasure (P.map (fun ω => (X t ω, R t ω k))) :=
      Measure.isProbabilityMeasure_map hXR.aemeasurable
    exact Integrable.of_bound hh.aestronglyMeasurable M (Filter.Eventually.of_forall fun p => by
      simpa [Real.norm_eq_abs] using hM p)
  rw [← integral_map hXR.aemeasurable hh.aestronglyMeasurable, hlaw, Measure.integral_compProd hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  have hfx : Measurable (f x) := hfm.comp (measurable_const.prodMk measurable_id)
  rw [hκapp, integral_withDensity_eq_integral_toReal_smul hfx
    (Filter.Eventually.of_forall fun r => by simp [hfdef])]
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  refine integral_congr_ae (hae.mono fun r hr => ?_)
  simp only [hfdef, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hglm.pos r hr _).le, mul_comm]
