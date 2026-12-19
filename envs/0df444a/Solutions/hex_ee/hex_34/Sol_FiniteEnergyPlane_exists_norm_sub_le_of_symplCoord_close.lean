-- Prove2me | solution 1 for FiniteEnergyPlane.exists_norm_sub_le_of_symplCoord_close
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T16:08:13.822184+00:00
-- url     : https://prove2.me/submissions/b5235000-a669-43b1-9b42-85c49e9c859a

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Mathlib
import Definitions.hex_62.hex_74.Def_FiniteEnergyPlane_OpenBook
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.hex_c9.hex_27.Thm_FiniteEnergyPlane_proj_mem_energySurface



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem secN_sc_pos (H : V 1 → ℝ) (y : V 1) : 0 < scaleToS H y := by
  unfold scaleToS; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

theorem secN_exp_smul (H : V 1 → ℝ) (y : V 1) :
    Real.exp (2 * aCoord H y) • proj H y = y := by
  have hr := secN_sc_pos H y
  simp only [aCoord, proj]
  rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
    Real.exp_neg, Real.exp_log hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- the derivative of `f` from the symplectization coordinates of `f` -/
theorem secN_fderiv (H : V 1 → ℝ) (f : ℂ → V 1) (x : ℂ)
    (hf : DifferentiableAt ℝ (fun y => symplCoord H (f y)) x) (v : ℂ) :
    fderiv ℝ f x v = Real.exp (2 * aCoord H (f x)) •
      ((2 * (fderiv ℝ (fun y => symplCoord H (f y)) x v).1) • proj H (f x) +
        (fderiv ℝ (fun y => symplCoord H (f y)) x v).2) := by
  have h1 : HasFDerivAt (fun y => aCoord H (f y)) _ x := hf.hasFDerivAt.fst
  have h2 : HasFDerivAt (fun y => proj H (f y)) _ x := hf.hasFDerivAt.snd
  have h3 := ((h1.const_mul 2).exp).smul h2
  have h5 := h3.congr_of_eventuallyEq (f₁ := f)
    (Eventually.of_forall fun y => (secN_exp_smul H (f y)).symm)
  rw [h5.fderiv]
  simp [smul_smul, smul_add, add_comm, mul_assoc]

/-- Closeness in symplectization coordinates gives relative closeness in `ℝ⁴`, to first order. -/
theorem exists_norm_sub_le_of_symplCoord_close_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₀ : ℂ → V 1) (x : ℂ) (η η' B : ℝ), f x ≠ 0 → f₀ x ≠ 0 →
      DifferentiableAt ℝ (fun y => symplCoord H (f y)) x →
      DifferentiableAt ℝ (fun y => symplCoord H (f₀ y)) x → η ≤ 1 / 2 →
      dist (symplCoord H (f x)) (symplCoord H (f₀ x)) ≤ η →
      ‖fderiv ℝ (fun y => symplCoord H (f y)) x - fderiv ℝ (fun y => symplCoord H (f₀ y)) x‖ ≤ η' →
      ‖fderiv ℝ (fun y => symplCoord H (f₀ y)) x‖ ≤ B →
      ‖f x - f₀ x‖ ≤ C * η * ‖f₀ x‖ ∧
        ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ ≤ C * (η' + B * η) * ‖f₀ x‖ := by
  have hSc := isCompact_energySurface H hH
  obtain ⟨P, hP⟩ := hSc.exists_bound_of_continuousOn (f := fun y : V 1 => y) continuousOn_id
  obtain ⟨m, hm, hml⟩ : ∃ m > 0, ∀ y ∈ energySurface H, m ≤ ‖y‖ := by
    rcases (energySurface H).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; simp⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hSc.exists_isMinOn h (f := fun y : V 1 => ‖y‖)
        continuous_norm.continuousOn
      refine ⟨‖y₀‖, norm_pos_iff.2 ?_, fun y hy => hmin hy⟩
      rintro rfl
      have := hH.2.2 0 hy₀
      simp at this
  set P' := max 1 P with hP'
  have hP'1 : 1 ≤ P' := le_max_left _ _
  refine ⟨(40 * P' + 40) / m, by positivity, fun f f₀ x η η' B hfx hf₀x hd hd₀ hη h0 h1 hB => ?_⟩
  set a := aCoord H (f x) with ha
  set a₀ := aCoord H (f₀ x) with ha₀
  set q := proj H (f x) with hq
  set q₀ := proj H (f₀ x) with hq₀
  have hη0 : 0 ≤ η := dist_nonneg.trans h0
  have hη'0 : 0 ≤ η' := (norm_nonneg _).trans h1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hqP : ‖q‖ ≤ P' := (hP _ (proj_mem_energySurface H hH _ hfx)).trans (le_max_right _ _)
  have hq₀P : ‖q₀‖ ≤ P' := (hP _ (proj_mem_energySurface H hH _ hf₀x)).trans (le_max_right _ _)
  have hq₀m : m ≤ ‖q₀‖ := hml _ (proj_mem_energySurface H hH _ hf₀x)
  have hda : |a - a₀| ≤ η := (le_trans (by rw [← Real.dist_eq]; exact le_max_left _ _) h0)
  have hdq : ‖q - q₀‖ ≤ η := by
    rw [← dist_eq_norm]; exact le_trans (le_max_right _ _) h0
  set E := Real.exp (2 * a) with hE
  set E₀ := Real.exp (2 * a₀) with hE₀
  have hE₀0 : 0 < E₀ := Real.exp_pos _
  have hEE : |E - E₀| ≤ 4 * η * E₀ := by
    have h2 : E - E₀ = E₀ * (Real.exp (2 * (a - a₀)) - 1) := by
      rw [hE, hE₀, mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h3 : |2 * (a - a₀)| ≤ 2 * η := by rw [abs_mul, abs_two]; linarith
    have h4 := Real.abs_exp_sub_one_le (h3.trans (by linarith))
    rw [h2, abs_mul, abs_of_pos hE₀0]
    have h5 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h3 zero_le_two))
      hE₀0.le
    linarith
  have hE3 : E ≤ 3 * E₀ := by
    have h2 := (abs_le.1 hEE).2
    nlinarith
  have hE0 : 0 < E := Real.exp_pos _
  have hf : f x = E • q := (secN_exp_smul H (f x)).symm
  have hf₀ : f₀ x = E₀ • q₀ := (secN_exp_smul H (f₀ x)).symm
  have hEn : E₀ * m ≤ ‖f₀ x‖ := by
    rw [hf₀, norm_smul, Real.norm_eq_abs, abs_of_pos hE₀0]
    exact mul_le_mul_of_nonneg_left hq₀m hE₀0.le
  have hfin : ∀ t : ℝ, 0 ≤ t → (40 * P' + 40) * t * E₀ ≤ (40 * P' + 40) / m * t * ‖f₀ x‖ := by
    intro t ht
    have : (40 * P' + 40) / m * t * ‖f₀ x‖ = (40 * P' + 40) * t * (‖f₀ x‖ / m) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hm).2 hEn) (by positivity)
  constructor
  · refine le_trans ?_ (hfin η hη0)
    have e1 : f x - f₀ x = E • (q - q₀) + (E - E₀) • q₀ := by
      rw [hf, hf₀, smul_sub, sub_smul]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE0]
    have h2 := mul_le_mul hE3 hdq (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul hEE hq₀P (norm_nonneg _) (by positivity)
    have h4 : 0 ≤ η * E₀ := by positivity
    have h5 : 0 ≤ η * E₀ * P' := by positivity
    nlinarith
  · have ht : 0 ≤ η' + B * η := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hfin _ ht) (norm_nonneg v))
    rw [ContinuousLinearMap.sub_apply, secN_fderiv H f x hd v, secN_fderiv H f₀ x hd₀ v]
    set d := fderiv ℝ (fun y => symplCoord H (f y)) x v with hdd
    set d₀ := fderiv ℝ (fun y => symplCoord H (f₀ y)) x v with hdd₀
    set n := ‖v‖ with hn
    have hn0 : 0 ≤ n := norm_nonneg v
    have h2 : ‖d - d₀‖ ≤ η' * n := by
      rw [hdd, hdd₀, ← ContinuousLinearMap.sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1 hn0)
    have h3 : ‖d₀‖ ≤ B * n :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hB hn0)
    have h4 : |d.1 - d₀.1| ≤ η' * n := (norm_fst_le (d - d₀)).trans h2
    have h5 : ‖d.2 - d₀.2‖ ≤ η' * n := (norm_snd_le (d - d₀)).trans h2
    have h6 : |d₀.1| ≤ B * n := (norm_fst_le d₀).trans h3
    have h7 : ‖d₀.2‖ ≤ B * n := (norm_snd_le d₀).trans h3
    have e1 : E • ((2 * d.1) • q + d.2) - E₀ • ((2 * d₀.1) • q₀ + d₀.2) =
        E • ((2 * (d.1 - d₀.1)) • q + (d.2 - d₀.2) + (2 * d₀.1) • (q - q₀)) +
          (E - E₀) • ((2 * d₀.1) • q₀ + d₀.2) := by
      module
    rw [e1]
    have h8 : ‖(2 * (d.1 - d₀.1)) • q + (d.2 - d₀.2) + (2 * d₀.1) • (q - q₀)‖ ≤
        2 * (η' * n) * P' + η' * n + 2 * (B * n) * η := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ h5)) ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
        exact mul_le_mul (by linarith) hqP (norm_nonneg _) (by positivity)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
        exact mul_le_mul (by linarith) hdq (norm_nonneg _) (by positivity)
    have h9 : ‖(2 * d₀.1) • q₀ + d₀.2‖ ≤ 2 * (B * n) * P' + B * n := by
      refine (norm_add_le _ _).trans (add_le_add ?_ h7)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
      exact mul_le_mul (by linarith) hq₀P (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE0]
    have h10 := mul_le_mul hE3 h8 (norm_nonneg _) (by positivity)
    have h11 := mul_le_mul hEE h9 (norm_nonneg _) (by positivity)
    have i1 : 0 ≤ E₀ * n * η' := by positivity
    have i2 : 0 ≤ E₀ * n * (B * η) := by positivity
    have i3 : 0 ≤ E₀ * n * η' * P' := by positivity
    have i4 : 0 ≤ E₀ * n * (B * η) * P' := by positivity
    nlinarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₀ : ℂ → V 1) (x : ℂ) (η η' B : ℝ), f x ≠ 0 → f₀ x ≠ 0 →
      DifferentiableAt ℝ (fun y => symplCoord H (f y)) x →
      DifferentiableAt ℝ (fun y => symplCoord H (f₀ y)) x → η ≤ 1 / 2 →
      dist (symplCoord H (f x)) (symplCoord H (f₀ x)) ≤ η →
      ‖fderiv ℝ (fun y => symplCoord H (f y)) x - fderiv ℝ (fun y => symplCoord H (f₀ y)) x‖ ≤ η' →
      ‖fderiv ℝ (fun y => symplCoord H (f₀ y)) x‖ ≤ B →
      ‖f x - f₀ x‖ ≤ C * η * ‖f₀ x‖ ∧
        ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ ≤ C * (η' + B * η) * ‖f₀ x‖ :=
  exists_norm_sub_le_of_symplCoord_close_aux H hH
