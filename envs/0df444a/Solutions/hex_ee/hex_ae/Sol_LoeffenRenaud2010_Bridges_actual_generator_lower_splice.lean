-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_generator_lower_splice
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:25:13.070385+00:00
-- url     : https://prove2.me/submissions/3fda39da-9b50-4537-9869-6478ffe4fe09

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (w f : ℝ → ℝ) (S K δ x : ℝ) (hδ : 0 < δ) (hx : 0 ≤ x)
    (hf : Measurable f) (ht : X.ν (Iic (-δ)) < ⊤)
    (hm : IntegrableOn (fun y : ℝ => |y|) (Iic (-δ)) X.ν)
    (hE : ∀ t ≥ -δ, f t=w t)
    (hLow : ∀ t, S+K*t ≤ f t) (hUp : ∀ t, f t ≤ w t)
    (hW : X.GeneratorIntegrable w x) :
    f x=w x ∧ deriv f x=deriv w x ∧ X.GeneratorIntegrable f x ∧ X.generator f x ≤ X.generator w x := by
  let μ := X.ν
  let F := SpectrallyNegativeLevy.generatorIntegrand f x
  let W := SpectrallyNegativeLevy.generatorIntegrand w x
  have heq : f =ᶠ[𝓝 x] w :=
    (eventually_gt_nhds (show -δ < x by linarith)).mono fun u hu => hE u hu.le
  have heq₀ : f x = w x := heq.self_of_nhds
  have heq₁ : deriv f x = deriv w x := heq.deriv_eq
  have heq₂ : iteratedDeriv 2 f x = iteratedDeriv 2 w x := heq.iteratedDeriv_eq 2
  have hK (y : ℝ) : F y ≤ W y := by
    dsimp [F,W,SpectrallyNegativeLevy.generatorIntegrand]
    rw [heq₀,heq₁]
    linarith [hUp (x+y)]
  have hFarMeas : Measurable F := by
    dsimp [F,SpectrallyNegativeLevy.generatorIntegrand]
    exact ((hf.comp (measurable_const.add measurable_id)).sub measurable_const).sub
      ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo))
  have hWfar : IntegrableOn W (Iic (-δ)) μ := hW.mono_set (fun _ h => (mem_Iic.mp h).trans_lt (neg_neg_of_pos hδ))
  let C := |S|+|K| * |x|+|w x|
  let L := |K|+|deriv w x|
  let E := fun y : ℝ => C+L * |y|
  have hI : IntegrableOn E (Iic (-δ)) μ :=
    (integrableOn_const (C := C) ht.ne).add (hm.const_mul L)
  have hlo (y : ℝ) : -E y ≤ F y := by
    let B := deriv w x*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y
    have hInd : |(Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
      by_cases h : y ∈ Ioo (-1 : ℝ) 1 <;> simp [h]
    have hB : |B| ≤ |deriv w x| * |y| := by
      dsimp [B]
      rw [abs_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left hInd (by positivity)).trans_eq (mul_one _)
    have hKy := neg_abs_le (K*y)
    have hKx := neg_abs_le (K*x)
    rw [abs_mul] at hKy hKx
    dsimp [F,SpectrallyNegativeLevy.generatorIntegrand,E,C,L]
    rw [heq₀,heq₁]
    change _ ≤ f (x+y)-w x-B
    linarith [hLow (x+y),le_abs_self (w x),le_abs_self B,neg_abs_le S]
  have hFfar : IntegrableOn F (Iic (-δ)) μ := by
    refine (hI.add hWfar.abs).mono' hFarMeas.aestronglyMeasurable (ae_of_all _ (fun y => ?_))
    change ‖F y‖ ≤ E y+|W y|
    rw [Real.norm_eq_abs]
    have hEn : 0 ≤ E y := by dsimp [E,C,L]; positivity
    rw [abs_le]
    constructor <;> linarith [hlo y,hK y,le_abs_self (W y),abs_nonneg (W y)]
  have hFnear : IntegrableOn F (Ioo (-δ) 0) μ := by
    apply (hW.mono_set (s := Ioo (-δ) 0) Ioo_subset_Iio_self).congr_fun _ measurableSet_Ioo
    intro y hy
    dsimp [F,W,SpectrallyNegativeLevy.generatorIntegrand]
    rw [heq₀,heq₁,hE (x+y) (by linarith [hy.1])]
  have hF : X.GeneratorIntegrable f x := by
    change IntegrableOn F (Iio (0 : ℝ)) μ
    have hu : Iic (-δ) ∪ Ioo (-δ) 0 = Iio 0 := by
      ext y
      simp only [mem_union,mem_Iic,mem_Ioo,mem_Iio]
      constructor
      · rintro (h|h)
        · linarith
        · exact h.2
      · intro h
        exact (le_or_gt y (-δ)).elim Or.inl (fun h' => Or.inr ⟨h',h⟩)
    rw [← hu]
    exact hFfar.union hFnear
  refine ⟨heq₀,heq₁,hF,?_⟩
  unfold SpectrallyNegativeLevy.generator
  rw [heq₂,heq₁]
  exact add_le_add_right (integral_mono hF hW hK) _
