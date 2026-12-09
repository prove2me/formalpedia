-- Prove2me | solution 1 for Noba2021.Bridges.discountedUniformGeneratorError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:27:52.097126+00:00
-- url     : https://prove2.me/submissions/df17f79b-de37-4758-adcd-88fd97ee0552

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (q : ℝ) (hq : 0≤q)
    (K : Set ℝ) (w g : ℝ → ℝ) (W G : ℝ) (hW : 0≤W) (hG : 0≤G)
    (hWB : ∀ y∈K, |w y|≤W) (hGB : ∀ y∈K, |g y|≤G)
    (V : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0)) (hapos : ∀ t, 0≤a t)
    (hStep : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ y∈K, |V t y-w y-t*g y|≤t*a t) :
    ∃ B : ℝ → ℝ, (∀ t, 0≤B t) ∧ Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0) ∧
       ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ y∈K,
       |Real.exp (-q*t)*V t y-w y-t*(g y-q*w y)|≤t*B t := by
  let d (t : ℝ) := Real.exp (-q*t)
  let B (t : ℝ) := a t + |d t-1| * G + |(d t-1)/t+q| * W
  have hdD : HasDerivAt d (-q) 0 := by
    simpa [d,Function.comp_def] using (Real.hasDerivAt_exp (-q*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (-q))
  have hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [d] using (hdD.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have hR : Tendsto (fun t => (d t-1)/t) (𝓝[>] (0:ℝ)) (𝓝 (-q)) := by
    simpa only [show d 0=1 by simp [d],zero_add,div_eq_mul_inv,smul_eq_mul,mul_comm] using
      hdD.tendsto_slope_zero_right
  have hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H := (ha.add (((hd.sub_const 1).abs).mul_const G)).add (((hR.add_const q).abs).mul_const W)
    simpa [B] using H
  refine ⟨B,fun t => add_nonneg (add_nonneg (hapos _) (mul_nonneg (abs_nonneg _) hG))
    (mul_nonneg (abs_nonneg _) hW),hB,?_⟩
  filter_upwards [hStep,self_mem_nhdsWithin] with t ht ht0
  have hp : (0:ℝ)<t := ht0
  have hd0 : 0≤d t := (Real.exp_pos _).le
  have hd1 : d t≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hp.le)
  intro y hy
  have he : d t*V t y-w y-t*(g y-q*w y)=
      d t*(V t y-w y-t*g y)+t*((d t-1)*g y)+t*(((d t-1)/t+q)*w y) := by
    field_simp [hp.ne'] <;> ring
  change |d t*V t y-w y-t*(g y-q*w y)|≤t*B t
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_nonneg hp.le,abs_of_nonneg hd0]
  have h1 := mul_le_mul_of_nonneg_left (ht y hy) hd0
  have h1' := mul_le_of_le_one_left (mul_nonneg hp.le (hapos t)) hd1
  have h2 := mul_le_mul_of_nonneg_left (hGB y hy) (abs_nonneg (d t-1))
  have h3 := mul_le_mul_of_nonneg_left (hWB y hy) (abs_nonneg ((d t-1)/t+q))
  calc
    _ ≤ t*a t + t*(|d t-1| * G)+t*(|(d t-1)/t+q| * W) :=
      add_le_add (add_le_add (h1.trans h1') (mul_le_mul_of_nonneg_left h2 hp.le))
        (mul_le_mul_of_nonneg_left h3 hp.le)
    _ = _ := by unfold B <;> ring
