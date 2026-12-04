-- Prove2me | solution 1 for FiniteEnergyPlane.norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T13:35:29.137145+00:00
-- url     : https://prove2.me/submissions/dbc53e9f-93b9-4087-a4e7-a0f5801d27f1

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped Real

theorem arc_repr_aux {s : ℝ} (hs : 0 < s) {z : ℂ} (hz1 : ‖z - 1‖ = s) (hz : ‖z‖ ≤ 1) :
    ∃ γ : ℝ, |γ| < π / 2 ∧ s / 2 ≤ Real.cos γ ∧
      z = 1 - (s : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) := by
  set q : ℂ := (1 - z) / (s : ℂ) with hqdef
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hq : ‖q‖ = 1 := by
    rw [hqdef, norm_div, norm_sub_rev, hz1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      div_self hs.ne']
  have hzq : z = 1 - (s : ℂ) * q := by
    rw [hqdef, mul_div_cancel₀ _ hs']; ring
  have hq2 : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq]; norm_num
  have hre : s / 2 ≤ q.re := by
    have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [hzq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub] at h1
    have h4 : s ^ 2 * (q.re * q.re + q.im * q.im) = s ^ 2 := by rw [hq2]; ring
    have h3 : s * (s - 2 * q.re) ≤ 0 := by nlinarith [h4]
    by_contra hcon
    push_neg at hcon
    have h5 : 0 < s - 2 * q.re := by linarith
    nlinarith [mul_pos hs h5]
  have hq0 : q ≠ 0 := by rw [← norm_ne_zero_iff, hq]; norm_num
  refine ⟨Complex.arg q, ?_, ?_, ?_⟩
  · exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  · rw [Complex.cos_arg hq0, hq, div_one]; exact hre
  · have h := Complex.norm_mul_exp_arg_mul_I q
    rw [hq, Complex.ofReal_one, one_mul] at h
    rw [h]; exact hzq

/-- Oscillation on arcs around a boundary point. -/
theorem norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (s η : ℝ) (hs : 0 < s) (hη : 0 ≤ η)
    (hc : ContinuousOn f (sphere 1 s ∩ closedBall 0 1))
    (hf : ∀ z ∈ sphere (1 : ℂ) s ∩ ball 0 1,
      DifferentiableAt ℝ f z ∧ ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ η) :
    ∀ z ∈ sphere (1 : ℂ) s ∩ closedBall 0 1, ∀ w ∈ sphere (1 : ℂ) s ∩ closedBall 0 1,
      ‖f z - f w‖ ≤ π * η := by
  intro z hz w hw
  have hz1 : ‖z - 1‖ = s := by simpa [dist_eq_norm] using hz.1
  have hw1 : ‖w - 1‖ = s := by simpa [dist_eq_norm] using hw.1
  obtain ⟨α, hα, hαc, rfl⟩ := arc_repr_aux hs hz1 (by simpa using hz.2)
  obtain ⟨β, hβ, hβc, rfl⟩ := arc_repr_aux hs hw1 (by simpa using hw.2)
  by_cases hab : α = β
  · subst hab; simp only [sub_self, norm_zero]; positivity
  set γ : ℝ → ℝ := fun t => α + t * (β - α) with hγ
  set ζ : ℝ → ℂ := fun t => 1 - (s : ℂ) * Complex.exp ((γ t : ℂ) * Complex.I) with hζ
  have hαI : α ∈ Icc (-(π / 2)) (π / 2) := by
    rw [abs_lt] at hα; exact ⟨hα.1.le, hα.2.le⟩
  have hβI : β ∈ Icc (-(π / 2)) (π / 2) := by
    rw [abs_lt] at hβ; exact ⟨hβ.1.le, hβ.2.le⟩
  have hγeq : ∀ t, γ t = (1 - t) • α + t • β := fun t => by
    simp only [hγ, smul_eq_mul]; ring
  -- strict concavity of cos gives interior points strictly inside the disk
  have hcos : ∀ t ∈ Ioo (0 : ℝ) 1, s / 2 < Real.cos (γ t) := by
    intro t ht
    have h := strictConcaveOn_cos_Icc.2 hαI hβI hab (sub_pos.mpr ht.2) ht.1 (by ring)
    rw [← hγeq] at h
    simp only [smul_eq_mul] at h
    nlinarith [ht.1, ht.2]
  have hnormsq : ∀ t, ‖ζ t‖ ^ 2 = 1 - 2 * s * Real.cos (γ t) + s ^ 2 := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [hζ, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_add]
    nlinarith [Real.sin_sq_add_cos_sq (γ t)]
  have hζ1 : ∀ t, ‖ζ t - 1‖ = s := by
    intro t
    simp only [hζ, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hζball : ∀ t ∈ Ioo (0 : ℝ) 1, ζ t ∈ sphere (1 : ℂ) s ∩ ball 0 1 := by
    intro t ht
    refine ⟨by simpa [dist_eq_norm] using hζ1 t, ?_⟩
    rw [mem_ball_zero_iff]
    have h := hnormsq t
    have hc' := hcos t ht
    have : ‖ζ t‖ ^ 2 < 1 := by nlinarith
    nlinarith [norm_nonneg (ζ t)]
  have hζcont : Continuous ζ := by
    simp only [hζ, hγ]; fun_prop
  have hζcl : MapsTo ζ (Icc (0 : ℝ) 1) (sphere (1 : ℂ) s ∩ closedBall 0 1) := by
    intro t ht
    refine ⟨by simpa [dist_eq_norm] using hζ1 t, ?_⟩
    rw [mem_closedBall_zero_iff]
    have h := hnormsq t
    have hcα : s / 2 ≤ Real.cos (γ t) := by
      have h2 := strictConcaveOn_cos_Icc.concaveOn.2 hαI hβI (sub_nonneg.mpr ht.2) ht.1
        (by ring)
      rw [← hγeq] at h2
      simp only [smul_eq_mul] at h2
      nlinarith [ht.1, ht.2]
    have : ‖ζ t‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith [norm_nonneg (ζ t)]
  set g : ℝ → E := f ∘ ζ with hg
  have hgc : ContinuousOn g (Icc 0 1) := hc.comp hζcont.continuousOn hζcl
  -- derivative of the path
  set ζ' : ℝ → ℂ := fun t =>
    -((s : ℂ) * (Complex.exp ((γ t : ℂ) * Complex.I) * (((β - α : ℝ) : ℂ) * Complex.I)))
    with hζ'
  have hζd : ∀ t, HasDerivAt ζ (ζ' t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => ((γ t : ℝ) : ℂ) * Complex.I)
        (((β - α : ℝ) : ℂ) * Complex.I) t := by
      have h0 : HasDerivAt γ (β - α) t := by
        simpa [hγ] using ((hasDerivAt_id t).mul_const (β - α)).const_add α
      simpa using h0.ofReal_comp.mul_const Complex.I
    have h2 := (h1.cexp.const_mul (s : ℂ)).const_sub 1
    simpa [hζ, hζ'] using h2
  have hζ'n : ∀ t, ‖ζ' t‖ = s * |β - α| := by
    intro t
    simp only [hζ', norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, one_mul]
  have hβα : |β - α| ≤ π := by
    rw [abs_le]; constructor <;> linarith [abs_lt.mp hα, abs_lt.mp hβ]
  have hgd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (fderiv ℝ f (ζ t) (ζ' t)) t := by
    intro t ht
    exact ((hf (ζ t) (hζball t ht)).1.hasFDerivAt).comp_hasDerivAt t (hζd t)
  have hgb : ∀ t ∈ Ioo (0 : ℝ) 1, ‖fderiv ℝ f (ζ t) (ζ' t)‖ ≤ π * η := by
    intro t ht
    have hb := (hf (ζ t) (hζball t ht)).2
    rw [hζ1 t] at hb
    calc ‖fderiv ℝ f (ζ t) (ζ' t)‖ ≤ ‖fderiv ℝ f (ζ t)‖ * ‖ζ' t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = (s * ‖fderiv ℝ f (ζ t)‖) * |β - α| := by rw [hζ'n]; ring
      _ ≤ η * π := mul_le_mul hb hβα (abs_nonneg _) hη
      _ = π * η := mul_comm _ _
  -- the bound between interior parameters
  have hin : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, ‖g b - g a‖ ≤ π * η := by
    have key : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, a ≤ b → ‖g b - g a‖ ≤ π * η := by
      intro a ha b hb hab'
      have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
        ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
      have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
        (f' := fun t => fderiv ℝ f (ζ t) (ζ' t)) (C := π * η)
        (fun x hx => (hgd x (hsub hx)).hasDerivWithinAt)
        (fun x hx => hgb x (hsub (Ico_subset_Icc_self hx))) b ⟨hab', le_rfl⟩
      have h1 : b - a ≤ 1 := by linarith [ha.1, hb.2]
      have h2 : 0 ≤ π * η := by positivity
      calc ‖g b - g a‖ ≤ π * η * (b - a) := h
        _ ≤ π * η * 1 := by gcongr
        _ = π * η := mul_one _
    intro a ha b hb
    rcases le_total a b with h | h
    · exact key a ha b hb h
    · rw [norm_sub_rev]; exact key b hb a ha h
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have hclosed : IsClosed (closedBall (0 : E) (π * η)) := isClosed_closedBall
  -- pass to the endpoints
  have hend : ∀ a ∈ Ioo (0 : ℝ) 1, ‖g 1 - g a‖ ≤ π * η := by
    intro a ha
    have hcw : ContinuousWithinAt (fun b => g b - g a) (Ioo 0 1) 1 :=
      ((hgc 1 ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self).sub continuousWithinAt_const
    have hmem := hcw.mem_closure (by rw [hcl]; exact ⟨zero_le_one, le_rfl⟩)
      (t := closedBall (0 : E) (π * η)) (fun b hb => by
        rw [mem_closedBall_zero_iff]; exact hin a ha b hb)
    rw [hclosed.closure_eq, mem_closedBall_zero_iff] at hmem
    exact hmem
  have hcw : ContinuousWithinAt (fun a => g 1 - g a) (Ioo 0 1) 0 :=
    continuousWithinAt_const.sub ((hgc 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self)
  have hmem := hcw.mem_closure (by rw [hcl]; exact ⟨le_rfl, zero_le_one⟩)
    (t := closedBall (0 : E) (π * η)) (fun a ha => by
      rw [mem_closedBall_zero_iff]; exact hend a ha)
  rw [hclosed.closure_eq, mem_closedBall_zero_iff] at hmem
  have hg0 : g 0 = f (1 - (s : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by
    simp [hg, hζ, hγ]
  have hg1 : g 1 = f (1 - (s : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) := by
    simp [hg, hζ, hγ]
  rw [hg0, hg1] at hmem
  rw [norm_sub_rev]; exact hmem

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped Real

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (s η : ℝ) (hs : 0 < s) (hη : 0 ≤ η)
    (hc : ContinuousOn f (sphere 1 s ∩ closedBall 0 1))
    (hf : ∀ z ∈ sphere (1 : ℂ) s ∩ ball 0 1,
      DifferentiableAt ℝ f z ∧ ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ η) :
    ∀ z ∈ sphere (1 : ℂ) s ∩ closedBall 0 1, ∀ w ∈ sphere (1 : ℂ) s ∩ closedBall 0 1,
      ‖f z - f w‖ ≤ π * η :=
  norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le_aux f s η hs hη hc hf
