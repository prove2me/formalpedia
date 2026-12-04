-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T10:54:24.899788+00:00
-- url     : https://prove2.me/submissions/a588f59f-822b-426d-af99-ed9515d65a56

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_75.hex_2c.Thm_FiniteEnergyPlane_uniformContinuousOn_halfDisk_of_eLpNorm_fderiv_lt_top
import Theorems.hex_25.hex_94.Thm_FiniteEnergyPlane_contDiffOn_one_closure_of_uniformContinuousOn_fderiv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.ContDiff.Operations



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

theorem contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top_aux {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (p : ℝ) (hp : 2 < p)
    (ρ : ℝ) (f : ℂ → F) (hc : ContinuousOn f {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ 2 f {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (h1 : eLpNorm (fderiv ℝ f) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (h2 : ∀ e : ℂ, eLpNorm (fderiv ℝ (fun z => fderiv ℝ f z e)) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤) :
    ∀ r < ρ, ContDiffOn ℝ 1 f {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} := by
  intro r hr
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hopen : ∀ a : ℝ, IsOpen {z : ℂ | ‖z‖ < a ∧ 0 < z.im} := fun a =>
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  set r' : ℝ := (r + ρ) / 2 with hr'
  set s : Set ℂ := {z : ℂ | ‖z‖ < r' ∧ 0 < z.im} with hsdef
  have hsD : s ⊆ {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  -- directional derivatives
  have hge : ∀ e : ℂ, ContDiffOn ℝ 1 (fun z => fderiv ℝ f z e) {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} :=
    fun e => (hs.fderiv_of_isOpen (hopen ρ) (by norm_num)).clm_apply contDiffOn_const
  have hU : ∀ e : ℂ, UniformContinuousOn (fun z => fderiv ℝ f z e) s := fun e =>
    uniformContinuousOn_halfDisk_of_eLpNorm_fderiv_lt_top p hp ρ _ (hge e) (h2 e) r'
      (by linarith)
  -- the operator norm on `ℂ →L[ℝ] F`
  have hop : ∀ L : ℂ →L[ℝ] F, ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
    intro L
    refine L.opNorm_le_bound (by positivity) fun v => ?_
    have hv : L v = v.re • L 1 + v.im • L Complex.I := by
      have : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [this]
      rw [map_add, map_smul, map_smul]
    rw [hv]
    calc ‖v.re • L 1 + v.im • L Complex.I‖
        ≤ ‖v.re • L 1‖ + ‖v.im • L Complex.I‖ := norm_add_le _ _
      _ = |v.re| * ‖L 1‖ + |v.im| * ‖L Complex.I‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖v‖ * ‖L 1‖ + ‖v‖ * ‖L Complex.I‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm v) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm v) (norm_nonneg _))
      _ = (‖L 1‖ + ‖L Complex.I‖) * ‖v‖ := by ring
  have hUf : UniformContinuousOn (fderiv ℝ f) s := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    obtain ⟨δ1, hδ1, hd1⟩ := Metric.uniformContinuousOn_iff.1 (hU 1) (ε / 2) (by linarith)
    obtain ⟨δ2, hδ2, hd2⟩ := Metric.uniformContinuousOn_iff.1 (hU Complex.I) (ε / 2) (by linarith)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx y hy hxy => ?_⟩
    have e1 := hd1 x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))
    have e2 := hd2 x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _))
    rw [dist_eq_norm] at e1 e2 ⊢
    calc ‖fderiv ℝ f x - fderiv ℝ f y‖
        ≤ ‖(fderiv ℝ f x - fderiv ℝ f y) 1‖ + ‖(fderiv ℝ f x - fderiv ℝ f y) Complex.I‖ :=
          hop _
      _ < ε / 2 + ε / 2 := by
          rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
          exact add_lt_add e1 e2
      _ = ε := by ring
  -- apply the closure lemma
  have hconv : Convex ℝ s := by
    have : s = ball (0 : ℂ) r' ∩ {c : ℂ | 0 < c.im} := by
      ext z; simp [hsdef, mem_ball, dist_zero_right]
    rw [this]
    exact (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hf : DifferentiableOn ℝ f s := (hs.differentiableOn (by norm_num)).mono hsD
  have hclos : closure s ⊆ {z : ℂ | ‖z‖ ≤ r' ∧ 0 ≤ z.im} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im))
  have hcont : ∀ y ∈ closure s, ContinuousWithinAt f s y := fun y hy =>
    (hc y ⟨by linarith [(hclos hy).1], (hclos hy).2⟩).mono
      (fun z hz => ⟨by linarith [hz.1], hz.2.le⟩)
  have hC1 := contDiffOn_one_closure_of_uniformContinuousOn_fderiv hconv (hopen r') hf hcont hUf
  refine hC1.mono ?_
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hxr : ‖x‖ < r' := by linarith [hx.1]
  set t : ℝ := min ε (r' - ‖x‖) / 2 with ht
  have ht0 : 0 < t := by have := lt_min hε (sub_pos.2 hxr); positivity
  have hte : t < ε := by have := min_le_left ε (r' - ‖x‖); linarith
  have htr : t < r' - ‖x‖ := by have := min_le_right ε (r' - ‖x‖); linarith
  have hnt : ‖(t : ℂ) * Complex.I‖ = t := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  refine ⟨x + (t : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · calc ‖x + (t : ℂ) * Complex.I‖ ≤ ‖x‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ < r' := by rw [hnt]; linarith
  · simp; linarith [hx.2]
  · rw [dist_eq_norm, show x - (x + (t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) by ring,
      norm_neg, hnt]
    exact hte

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory
open scoped ContDiff ENNReal

theorem solution {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (p : ℝ) (hp : 2 < p)
    (ρ : ℝ) (f : ℂ → F) (hc : ContinuousOn f {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ 2 f {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (h1 : eLpNorm (fderiv ℝ f) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (h2 : ∀ e : ℂ, eLpNorm (fderiv ℝ (fun z => fderiv ℝ f z e)) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤) :
    ∀ r < ρ, ContDiffOn ℝ 1 f {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} :=
  contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top_aux p hp ρ f hc hs h1 h2
