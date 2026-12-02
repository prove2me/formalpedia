-- Prove2me | solution 1 for HellingerSubadd.lemmaA11_eq95
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:42:06.704871+00:00
-- url     : https://prove2.me/submissions/34919de2-850c-473b-b31c-94cd999cb5d1

import Mathlib
import Definitions.hex_b5.hex_fe.Def_HellingerSubadd_hellingerSq

open MeasureTheory
open scoped ENNReal

private noncomputable def amp {α : Type*} [MeasurableSpace α] (μ τ : Measure α) (x : α) : ℝ :=
  Real.sqrt (μ.rnDeriv τ x).toReal

private theorem meas_amp {α : Type*} [MeasurableSpace α] (μ τ : Measure α) :
    Measurable (amp μ τ) :=
  (Measure.measurable_rnDeriv μ τ).ennreal_toReal.sqrt

private theorem amp_L2 {α : Type*} [MeasurableSpace α] (μ τ : Measure α)
    [IsFiniteMeasure μ] : MemLp (amp μ τ) 2 τ := by
  rw [memLp_two_iff_integrable_sq (meas_amp μ τ).aestronglyMeasurable]
  have he : (fun x => amp μ τ x ^ 2) = fun x => (μ.rnDeriv τ x).toReal := by
    funext x
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  rw [he]
  exact integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ τ).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top μ τ).ne

private theorem abs_integral_product_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x*g x ∂μ| ≤ Real.sqrt ((∫ x, (f x)^2 ∂μ)*(∫ x, (g x)^2 ∂μ)) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hconj : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have hh := integral_mul_norm_le_Lp_mul_Lq hconj (htwo.symm ▸ hf) (htwo.symm ▸ hg)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at hh
  rw [Real.sqrt_mul (integral_nonneg fun x => sq_nonneg (f x))]
  calc
    _ ≤ ∫ x, |f x*g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := by simpa only [abs_mul] using hh

private theorem eq94 {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : α → ℝ) (hh : Measurable h) (R : ℝ)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ R) (hν : ∀ᵐ x ∂ν, 0 ≤ h x ∧ h x ≤ R) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν|
      ≤ Real.sqrt (2 * R * (∫ x, h x ∂μ + ∫ x, h x ∂ν) * (HellingerSubadd.hellingerSq μ ν).toReal) := by
  let τ := μ+ν
  have hr : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hμ.exists
    exact hx.1.trans hx.2
  have hb : ∀ᵐ x ∂τ, 0 ≤ h x ∧ h x ≤ R := ae_add_measure_iff.2 ⟨hμ,hν⟩
  have hsμ : μ ≪ τ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hsν : ν ≪ τ := (Measure.le_add_left le_rfl).absolutelyContinuous
  let m (ω : Measure α) (x : α) := (ω.rnDeriv τ x).toReal * h x
  have hm₀ (ω : Measure α) : Measurable (m ω) :=
    (Measure.measurable_rnDeriv ω τ).ennreal_toReal.mul hh
  have hmi (ω : Measure α) [IsFiniteMeasure ω] : Integrable (m ω) τ := by
    have hmi' := (integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv ω τ).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top ω τ).ne).mul_const R
    refine hmi'.mono' (hm₀ ω).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    have hp : 0 ≤ (ω.rnDeriv τ x).toReal := ENNReal.toReal_nonneg
    change ‖(ω.rnDeriv τ x).toReal * h x‖ ≤ (ω.rnDeriv τ x).toReal * R
    rw [Real.norm_of_nonneg (mul_nonneg hp hx.1)]
    exact mul_le_mul_of_nonneg_left hx.2 hp
  let f := amp μ τ - amp ν τ
  let g : α → ℝ := fun x => h x * (amp μ τ x + amp ν τ x)
  have hf : MemLp f 2 τ := (amp_L2 μ τ).sub (amp_L2 ν τ)
  have hgm : Measurable g := hh.mul ((meas_amp μ τ).add (meas_amp ν τ))
  have hgBound : ∀ᵐ x ∂τ, (g x)^2 ≤ (2*R)*(m μ x+m ν x) := by
    filter_upwards [hb] with x hx
    let a := amp μ τ x
    let b := amp ν τ x
    have ha : a^2 = (μ.rnDeriv τ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hb' : b^2 = (ν.rnDeriv τ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    change (h x*(a+b))^2 ≤ (2*R)*((μ.rnDeriv τ x).toReal*h x+(ν.rnDeriv τ x).toReal*h x)
    rw [← ha, ← hb']
    calc
      _ = (h x)^2 * (a+b)^2 := by ring
      _ ≤ (R*h x) * (a+b)^2 := by
        gcongr
        rw [pow_two]; exact mul_le_mul_of_nonneg_right hx.2 hx.1
      _ ≤ (R*h x) * (2*(a^2+b^2)) := by
        exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a-b)]) (mul_nonneg hr hx.1)
      _ = _ := by ring
  have hright : Integrable (fun x => (2*R)*(m μ x+m ν x)) τ :=
    ((hmi μ).add (hmi ν)).const_mul _
  have hg : MemLp g 2 τ := by
    apply (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2
    refine hright.mono' (hgm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hgBound] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg (g x))]
  have hfp : (∫ x, (f x)^2 ∂τ) = (HellingerSubadd.hellingerSq μ ν).toReal := by
    rw [HellingerSubadd.hellingerSq]
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg (f x)) (hf.aestronglyMeasurable.pow 2)
  have hgp : (∫ x, (g x)^2 ∂τ) ≤ 2 * R * ((∫ x, h x ∂μ) + (∫ x, h x ∂ν)) := by
    calc
      _ ≤ ∫ x, (2*R)*(m μ x+m ν x) ∂τ :=
        integral_mono_ae ((memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).1 hg) hright hgBound
      _ = _ := by
        rw [integral_const_mul, integral_add (hmi μ) (hmi ν)]
        exact congrArg (fun z => 2*R*z) (congrArg₂ (·+·)
          (integral_toReal_rnDeriv_mul hsμ) (integral_toReal_rnDeriv_mul hsν))
  have hfg : (∫ x, f x * g x ∂τ) = (∫ x, h x ∂μ) - (∫ x, h x ∂ν) := by
    have he : ∀ x, f x*g x = m μ x - m ν x := by
      intro x
      dsimp [f,g,m,amp]
      have ha := Real.sq_sqrt (show 0 ≤ (μ.rnDeriv τ x).toReal from ENNReal.toReal_nonneg)
      have hb' := Real.sq_sqrt (show 0 ≤ (ν.rnDeriv τ x).toReal from ENNReal.toReal_nonneg)
      calc
        _ = (Real.sqrt (μ.rnDeriv τ x).toReal ^ 2 -
          Real.sqrt (ν.rnDeriv τ x).toReal ^ 2) * h x := by ring
        _ = _ := by rw [ha, hb']; ring
    simp_rw [he]
    rw [integral_sub (hmi μ) (hmi ν)]
    exact congrArg₂ (·-·) (integral_toReal_rnDeriv_mul hsμ) (integral_toReal_rnDeriv_mul hsν)
  rw [← hfg]
  refine (abs_integral_product_le_sqrt hf hg).trans (Real.sqrt_le_sqrt ?_)
  rw [hfp]
  calc
    _ ≤ (HellingerSubadd.hellingerSq μ ν).toReal * (2 * R * ((∫ x, h x ∂μ) + (∫ x, h x ∂ν))) :=
      mul_le_mul_of_nonneg_left hgp ENNReal.toReal_nonneg
    _ = _ := by ring

private theorem expectation_bound_of_square_root (x y c : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : |x-y| ≤ Real.sqrt (2*c*(x+y))) :
    x ≤ 3*y+4*c := by
  by_contra! hn
  let z := x-(3*y+4*c)
  have hz : 0 < z := sub_pos.mpr hn
  have hxy : 0 ≤ x-y := by linarith
  have harg : 0 ≤ 2*c*(x+y) := by positivity
  have hsmall : (x-y)^2 ≤ 2*c*(x+y) := by
    have hh : x-y ≤ Real.sqrt (2*c*(x+y)) := by simpa [abs_of_nonneg hxy] using h
    have hsq := (sq_le_sq₀ hxy (Real.sqrt_nonneg _)).2 hh
    rwa [Real.sq_sqrt harg] at hsq
  have heq : x = z+3*y+4*c := by dsimp [z]; ring
  rw [heq] at hsmall
  have hpos : 0 < 4*y^2+8*c*y+8*c^2+4*y*z+6*c*z+z^2 := by positivity
  nlinarith only [hsmall, hpos]
theorem solution {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : α → ℝ) (hh : Measurable h) (R : ℝ)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ R) (hν : ∀ᵐ x ∂ν, 0 ≤ h x ∧ h x ≤ R) :
    ∫ x, h x ∂μ ≤ 3 * ∫ x, h x ∂ν + 4 * R * (HellingerSubadd.hellingerSq μ ν).toReal := by
  let x := ∫ a, h a ∂μ
  let y := ∫ a, h a ∂ν
  let d := (HellingerSubadd.hellingerSq μ ν).toReal
  have hx : 0 ≤ x := integral_nonneg_of_ae (hμ.mono fun _ hx => hx.1)
  have hy : 0 ≤ y := integral_nonneg_of_ae (hν.mono fun _ hx => hx.1)
  have hr : 0 ≤ R := by
    obtain ⟨a, ha⟩ := hμ.exists
    exact ha.1.trans ha.2
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have he : 2 * R * (x+y) * d = 2 * (R*d) * (x+y) := by ring
  have h94 := eq94 μ ν h hh R hμ hν
  change |x-y| ≤ Real.sqrt (2 * R * (x+y) * d) at h94
  rw [he] at h94
  change x ≤ 3*y+4*R*d
  calc
    _ ≤ 3*y+4*(R*d) := expectation_bound_of_square_root x y (R*d) hx hy (mul_nonneg hr hd) h94
    _ = _ := by ring
#print axioms solution
