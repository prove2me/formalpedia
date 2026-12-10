-- Prove2me | solution 1 for Mata2024.Bridges.generatorIdentityWithStoppedSource
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:09:59.3495+00:00
-- url     : https://prove2.me/submissions/a70cf094-1ff2-4f42-a459-aa4a86f7a592

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (T : ℝ → ℝ) (w Γ q : ℝ)
    (a b H : ℝ → ℝ) (c : ℝ)
    (hH : Tendsto (fun t => H t/t) (𝓝[>] (0:ℝ)) (𝓝 c))
    (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0)) (hb : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 0))
    (hApprox : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |T t-w-t*Γ| ≤ t*a t)
    (hHarmonic : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |Real.exp (-q*t)*T t-w+H t| ≤ t*b t) :
    Γ-q*w+c=0 := by
  let R (t : ℝ) := (T t-w)/t
  have hRat : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 Γ) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ha
    filter_upwards [hApprox,self_mem_nhdsWithin] with t ht ht₀
    have hp : 0<t := ht₀
    rw [Real.norm_eq_abs,show R t-Γ=(T t-w-t*Γ)/t by unfold R; field_simp [hp.ne'] <;> ring,
      abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using ht)
  let S (t : ℝ) := (Real.exp (-q*t)*T t-w)/t
  let U (t : ℝ) := (Real.exp (-q*t)*T t-w+H t)/t
  have hS : Tendsto U (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hb
    filter_upwards [hHarmonic,self_mem_nhdsWithin] with t ht h₀
    have hp : 0<t := h₀
    rw [Real.norm_eq_abs,show U t=(Real.exp (-q*t)*T t-w+H t)/t from rfl,abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using ht)
  have heD : HasDerivAt (fun t : ℝ => Real.exp (-q*t)) (-q) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-q*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (-q))
  have heΔ : Tendsto (fun t => (Real.exp (-q*t)-1)/t) (𝓝[>] (0:ℝ)) (𝓝 (-q)) := by
    simpa only [mul_zero,Real.exp_zero,zero_add,div_eq_mul_inv,smul_eq_mul,mul_comm] using
      heD.tendsto_slope_zero_right
  have he : Tendsto (fun t : ℝ => Real.exp (-q*t)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [mul_zero,Real.exp_zero] using (heD.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have K := (he.mul hRat).add (heΔ.mul_const w)
  have HS : Tendsto S (𝓝[>] (0:ℝ)) (𝓝 (Γ-q*w)) := by
    have h' := K.congr' (f₂:=S) ?_
    · simpa only [one_mul,neg_mul,sub_eq_add_neg] using h'
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hp : 0<t := ht
      unfold R S
      field_simp [hp.ne'] <;> ring
  have E : U = (fun t => S t + H t/t) := by
    funext t
    simp only [U,S,add_div]
  exact tendsto_nhds_unique (E.symm ▸ HS.add hH) hS
