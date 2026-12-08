-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_mean_of_right_exponential_slope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:16:50.650488+00:00
-- url     : https://prove2.me/submissions/437c3ba6-b1cb-493c-9935-4386f380b150

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (hExp : ∀ t : ℝ, 0 < t → t ≤ 1 → Integrable (fun x => Real.exp (t*Y x)) μ)
    (m : ℝ)
    (hm : Tendsto (fun t => ((∫ x, Real.exp (t*Y x) ∂μ)-μ.real univ)/t)
      (𝓝[>] (0 : ℝ)) (𝓝 m)) :
    Integrable Y μ := by
  let L : Ω → ℝ := fun x => Real.exp (Y x)-1
  let S : ℝ → Ω → ℝ := fun t x => (Real.exp (t*Y x)-1)/t
  let G : ℝ → Ω → ℝ := fun t x => L x-S t x
  have hL : Integrable L μ := by
    change Integrable ((fun x => Real.exp (Y x)) - (fun _ : Ω => (1 : ℝ))) μ
    simpa only [one_mul] using (hExp 1 zero_lt_one le_rfl).sub (integrable_const 1)
  have hB (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (x : Ω) : 0 ≤ G t x := by
    have H := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (Y x))
       (sub_nonneg.mpr ht1) ht.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at H
    change 0 ≤ Real.exp (Y x)-1-(Real.exp (t*Y x)-1)/t
    rw [sub_nonneg,div_le_iff₀ ht]
    nlinarith
  have hGI (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : Integrable (G t) μ :=
    hL.sub (((hExp t ht ht1).sub (integrable_const 1)).div_const t)
  have hGm (t : ℝ) : Measurable (G t) :=
    (Real.continuous_exp.measurable.comp hY |>.sub measurable_const).sub
      (((Real.continuous_exp.measurable.comp (measurable_const.mul hY)).sub measurable_const).div_const t)
  have hGT : Tendsto (fun t => ∫ x, G t x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 ((∫ x, L x ∂μ)-m)) := by
    apply (hm.const_sub (∫ x, L x ∂μ)).congr'
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin,h1] with t ht ht1
    change (∫ x,L x ∂μ) - ((∫ x,Real.exp (t*Y x) ∂μ)-μ.real univ)/t = ∫ x,G t x ∂μ
    rw [show (∫ x,G t x ∂μ) = (∫ x,L x ∂μ)-(∫ x,S t x ∂μ) from
      integral_sub hL (((hExp t ht ht1).sub (integrable_const 1)).div_const t)]
    unfold S
    rw [integral_div,integral_sub (hExp t ht ht1) (integrable_const 1),integral_const]
    simp
  have hp (x : Ω) : Tendsto (fun t => G t x) (𝓝[>] (0 : ℝ)) (𝓝 (L x-Y x)) := by
    have HH : HasDerivAt (fun t : ℝ => Real.exp (t*Y x)) (Y x) 0 :=
      by simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Y x)).exp)
    have H' := HH.tendsto_slope_zero_right
    simpa [G,S,zero_add,zero_mul,Real.exp_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using H'.const_sub (L x)
  let A := fun x => L x-Y x
  have hA : Measurable A := (Real.continuous_exp.measurable.comp hY |>.sub measurable_const).sub hY
  have hA0 : 0 ≤ᵐ[μ] A := ae_of_all _ fun x => by
    dsimp [A,L]
    linarith [Real.add_one_le_exp (Y x)]
  have FDA := lintegral_liminf_le (μ := μ) (u := 𝓝[>] (0 : ℝ))
      (f := fun t x => ENNReal.ofReal (G t x)) (fun t => (hGm t).ennreal_ofReal)
  have hfR : Tendsto (fun t => ∫⁻ x, ENNReal.ofReal (G t x) ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal ((∫ x, L x ∂μ)-m))) := by
    apply ((ENNReal.continuous_ofReal.tendsto _).comp hGT).congr'
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin,h1] with t ht ht1
    exact ofReal_integral_eq_lintegral_ofReal (hGI t ht ht1) (ae_of_all _ (hB t ht ht1))
  have hl (x : Ω) : liminf (fun t => ENNReal.ofReal (G t x)) (𝓝[>] (0 : ℝ)) = ENNReal.ofReal (A x) :=
    ((ENNReal.continuous_ofReal.tendsto _).comp (hp x)).liminf_eq
  simp_rw [hl, hfR.liminf_eq] at FDA
  have hAi : Integrable A μ := (lintegral_ofReal_ne_top_iff_integrable hA.aestronglyMeasurable hA0).mp
    (ne_of_lt (FDA.trans_lt ENNReal.ofReal_lt_top))
  have H := hL.sub hAi
  apply H.congr
  exact ae_of_all _ fun x => by dsimp [A]; ring
