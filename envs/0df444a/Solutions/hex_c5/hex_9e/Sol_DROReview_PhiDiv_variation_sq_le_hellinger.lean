-- Prove2me | solution 1 for DROReview.PhiDiv.variation_sq_le_hellinger
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T20:42:38.313694+00:00
-- url     : https://prove2.me/submissions/8b1cd9b0-6e28-4c61-baad-a07aac84a7d9

import Mathlib
import Definitions.hex_92.hex_71.Def_DROReview_PhiDiv_phiDiv
import Definitions.hex_5e.hex_de.Def_DROReview_PhiDiv_generators

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace DROReview.PhiDiv

private theorem inverse_nnreal_atTop : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

theorem phiV_slope_one : phiSlope phiV = 1 := by
  have hlim : Tendsto (fun t : ℝ≥0 => (1 : ℝ) - (t : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub inverse_nnreal_atTop
  unfold phiSlope
  apply Filter.Tendsto.limsup_eq
  have h := ENNReal.tendsto_ofReal hlim
  refine (by simpa using h : Tendsto (fun t : ℝ≥0 => ENNReal.ofReal (1 - (t : ℝ)⁻¹)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
  have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hden : (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) := by simp
  rw [phiV, hden, ← ENNReal.ofReal_div_of_pos ht0, abs_of_nonneg (sub_nonneg.mpr ht')]
  congr 1
  field_simp

theorem phiH_slope_one : phiSlope phiH = 1 := by
  have hlim : Tendsto (fun t : ℝ≥0 => (1 - Real.sqrt ((t : ℝ)⁻¹))^2) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp inverse_nnreal_atTop)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).pow 2
  unfold phiSlope
  apply Filter.Tendsto.limsup_eq
  have h := ENNReal.tendsto_ofReal hlim
  refine (by simpa using h : Tendsto (fun t : ℝ≥0 => ENNReal.ofReal ((1 - Real.sqrt ((t : ℝ)⁻¹))^2)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
  have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hden : (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) := by simp
  have hs := Real.sq_sqrt ht0.le
  have hsp := Real.sqrt_pos.mpr ht0
  rw [phiH, hden, ← ENNReal.ofReal_div_of_pos ht0, Real.sqrt_inv]
  congr 1
  field_simp
  linear_combination -((1 - Real.sqrt (t : ℝ))^2) * hs

end DROReview.PhiDiv


private noncomputable def droHellSq {Ξ : Type*} [MeasurableSpace Ξ] (P Q : Measure Ξ) : ℝ≥0∞ :=
  let τ := P+Q
  ∫⁻ x, ENNReal.ofReal ((Real.sqrt (P.rnDeriv τ x).toReal - Real.sqrt (Q.rnDeriv τ x).toReal)^2) ∂τ

namespace DROReview.PhiDiv

theorem phiV_integral_abs {Ξ : Type*} [MeasurableSpace Ξ] (P Q : ProbabilityMeasure Ξ) :
    phiDiv phiV P Q = ∫⁻ x, ENNReal.ofReal
      |(P.toMeasure.rnDeriv (P.toMeasure+Q.toMeasure) x).toReal -
        (Q.toMeasure.rnDeriv (P.toMeasure+Q.toMeasure) x).toReal| ∂(P.toMeasure+Q.toMeasure) := by
  let τ := P.toMeasure+Q.toMeasure
  unfold phiDiv
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_ne_top P.toMeasure τ, Measure.rnDeriv_ne_top Q.toMeasure τ] with x hp hq
  let p := P.toMeasure.rnDeriv τ x
  let q := Q.toMeasure.rnDeriv τ x
  change (if q=0 then p * phiSlope phiV else q * phiV (p/q).toNNReal) = ENNReal.ofReal |p.toReal-q.toReal|
  by_cases h : q=0
  · simp only [h, if_true, phiV_slope_one, mul_one, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_toReal hp).symm
  · rw [if_neg h, phiV, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_div]
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos h hq
    have hqa : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq).symm
    rw [show ∀ z : ℝ, q * ENNReal.ofReal z = ENNReal.ofReal (q.toReal*z) from
      fun z => by rw [ENNReal.ofReal_mul hq0.le, ENNReal.ofReal_toReal hq]]
    congr 1
    rw [show q.toReal * |p.toReal / q.toReal - 1| = |q.toReal * (p.toReal / q.toReal - 1)| by
      rw [abs_mul, abs_of_nonneg hq0.le]]
    congr 1
    field_simp

theorem phiH_eq_sq {Ξ : Type*} [MeasurableSpace Ξ] (P Q : ProbabilityMeasure Ξ) :
    phiDiv phiH P Q = droHellSq P.toMeasure Q.toMeasure := by
  let τ := P.toMeasure+Q.toMeasure
  unfold phiDiv droHellSq
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_ne_top P.toMeasure τ, Measure.rnDeriv_ne_top Q.toMeasure τ] with x hp hq
  let p := P.toMeasure.rnDeriv τ x
  let q := Q.toMeasure.rnDeriv τ x
  change (if q=0 then p * phiSlope phiH else q * phiH (p/q).toNNReal) =
    ENNReal.ofReal ((Real.sqrt p.toReal - Real.sqrt q.toReal)^2)
  by_cases h : q=0
  · simp only [h, if_true, phiH_slope_one, mul_one, ENNReal.toReal_zero, Real.sqrt_zero, sub_zero, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_toReal hp).symm
  · rw [if_neg h, phiH, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_div]
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos h hq
    have hqa : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq).symm
    rw [show ∀ z : ℝ, q * ENNReal.ofReal z = ENNReal.ofReal (q.toReal*z) from
      fun z => by rw [ENNReal.ofReal_mul hq0.le, ENNReal.ofReal_toReal hq]]
    congr 1
    rw [Real.sqrt_div ENNReal.toReal_nonneg]
    have hs : (Real.sqrt q.toReal)^2 = q.toReal := Real.sq_sqrt hq0.le
    calc
      _ = (Real.sqrt q.toReal * (Real.sqrt p.toReal / Real.sqrt q.toReal - 1))^2 := by rw [mul_pow, hs]
      _ = _ := by
        congr 1
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hq0)]

end DROReview.PhiDiv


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


open DROReview.PhiDiv

theorem solution {Ξ : Type*} [MeasurableSpace Ξ] (P Q : ProbabilityMeasure Ξ) :
    (1 / 4 : ENNReal) * (phiDiv phiV P Q)^2 ≤ phiDiv phiH P Q := by
  let τ := P.toMeasure + Q.toMeasure
  let a := amp P.toMeasure τ
  let b := amp Q.toMeasure τ
  let f := fun x => |a x-b x|
  let g := fun x => a x+b x
  let v := fun x => |(P.toMeasure.rnDeriv τ x).toReal-(Q.toMeasure.rnDeriv τ x).toReal|
  have ha : MemLp a 2 τ := amp_L2 _ _
  have hb : MemLp b 2 τ := amp_L2 _ _
  have hf : MemLp f 2 τ := (ha.sub hb).norm
  have hg : MemLp g 2 τ := ha.add hb
  have hai : (∫ x, (a x)^2 ∂τ) = 1 := by
    simp only [a, amp, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [Measure.integral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))]
    simp
  have hbi : (∫ x, (b x)^2 ∂τ) = 1 := by
    simp only [b, amp, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [Measure.integral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))]
    simp
  have hv : (fun x => f x*g x) = v := by
    funext x
    have hx : 0 ≤ g x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    dsimp only [f, v]
    rw [← abs_of_nonneg hx, ← abs_mul]
    congr 1
    calc
      (a x-b x)*g x = (a x)^2-(b x)^2 := by dsimp [g]; ring
      _ = _ := by simp [a,b,amp,Real.sq_sqrt ENNReal.toReal_nonneg]
  have hvpos : 0 ≤ ∫ x, v x ∂τ := integral_nonneg fun _ => abs_nonneg _
  have hI : Integrable v τ := hv ▸ hf.integrable_mul hg
  have hgB : (∫ x, (g x)^2 ∂τ) ≤ 4 := by
    calc
      _ ≤ ∫ x, 2 * ((a x)^2+(b x)^2) ∂τ := by
        apply integral_mono hg.integrable_sq ((ha.integrable_sq.add hb.integrable_sq).const_mul 2)
        intro x
        change (a x+b x)^2 ≤ 2*((a x)^2+(b x)^2)
        nlinarith [sq_nonneg (a x-b x)]
      _ = _ := by rw [integral_const_mul, integral_add ha.integrable_sq hb.integrable_sq, hai,hbi]; norm_num
  have hfpos : 0 ≤ ∫ x, (f x)^2 ∂τ := integral_nonneg fun _ => sq_nonneg _
  have hgpos : 0 ≤ ∫ x, (g x)^2 ∂τ := integral_nonneg fun _ => sq_nonneg _
  have hCS := abs_integral_product_le_sqrt hf hg
  change |∫ x, (fun y => f y*g y) x ∂τ| ≤ _ at hCS
  rw [hv, abs_of_nonneg hvpos] at hCS
  have hsq := (sq_le_sq₀ hvpos (Real.sqrt_nonneg _)).2 hCS
  rw [Real.sq_sqrt (mul_nonneg hfpos hgpos)] at hsq
  have hfinal : (1/4 : ℝ)*(∫ x, v x ∂τ)^2 ≤ ∫ x, (f x)^2 ∂τ := by
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hgB hfpos]
  have hHE : droHellSq P.toMeasure Q.toMeasure =
      ENNReal.ofReal (∫ x, (f x)^2 ∂τ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ => sq_nonneg _)]
    simp [droHellSq, f,a,b,amp,τ, sq_abs]
  rw [phiV_integral_abs, phiH_eq_sq, hHE]
  change (1/4 : ENNReal) * (∫⁻ x, ENNReal.ofReal (v x) ∂τ)^2 ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ => abs_nonneg _),
    ← ENNReal.ofReal_pow hvpos]
  have hc : (1/4 : ENNReal) = ENNReal.ofReal (1/4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4)]
    norm_num
  rw [hc]
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4)]
  exact ENNReal.ofReal_le_ofReal hfinal


#print axioms solution
