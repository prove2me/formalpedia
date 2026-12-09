-- Prove2me | solution 1 for Helfgott.zetaF_func_eq_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T11:48:20.976506+00:00
-- url     : https://prove2.me/submissions/96699adf-f043-4137-8d3b-b7007da497b9

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
open Complex MeasureTheory Set Filter Metric
open scoped Real
open Helfgott

theorem zf_of_ne {s : ℂ} (hs : s ≠ 1) : zetaF s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

theorem zf_one : zetaF 1 = 1 := Function.update_self _ _ _

theorem dAt_zetaF {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ zetaF s := by
  have : zetaF =ᶠ[nhds s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using zf_of_ne ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    this

theorem d_zetaF : Differentiable ℂ zetaF := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact dAt_zetaF hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact dAt_zetaF ht
    · simpa only [zetaF, continuousAt_update_same] using riemannZeta_residue_one

theorem zetaF_left_eq_b {w : ℂ} (hw0 : w ≠ 0) (hre : w.re ≤ 1 / 4) :
    zetaF w = (w - 1) * (2 * (2 * π) ^ (-(1 - w)) * Complex.Gamma (1 - w) *
      Complex.sin (π * w / 2) * (zetaF (1 - w) / (-w))) := by
  have hw1 : w ≠ 1 := by intro h; rw [h] at hre; simp at hre; linarith
  have h1w : 1 - w ≠ 1 := by intro h; apply hw0; linear_combination -h
  have hFE := riemannZeta_one_sub (s := 1 - w) (fun n h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) h1w
  rw [show 1 - (1 - w) = w by ring] at hFE
  rw [zf_of_ne hw1, hFE, zf_of_ne h1w]
  have hcos : Complex.cos (π * (1 - w) / 2) = Complex.sin (π * w / 2) := by
    rw [show (π : ℂ) * (1 - w) / 2 = π / 2 - π * w / 2 by ring, Complex.cos_pi_div_two_sub]
  rw [hcos]
  field_simp
  ring

theorem zf_nz_re_zero {s : ℂ} (h0 : s.re = 0) : zetaF s ≠ 0 := by
  by_cases hs0 : s = 0
  · subst hs0; rw [zf_of_ne (by norm_num), riemannZeta_zero]; norm_num
  rw [zetaF_left_eq_b hs0 (by rw [h0]; norm_num)]
  have hs1 : s ≠ 1 := by intro h; rw [h] at h0; simp at h0
  have hre1 : (1 - s).re = 1 := by simp [h0]
  have h1s : 1 - s ≠ 1 := by intro h; apply hs0; linear_combination -h
  refine mul_ne_zero (sub_ne_zero.2 hs1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    two_ne_zero ?_) ?_) ?_) (div_ne_zero ?_ (neg_ne_zero.2 hs0)))
  · rw [Complex.cpow_ne_zero_iff]; left
    exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  · apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    rw [hre1] at this; simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    apply hs0
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hs : s = 2 * (k : ℂ) := by
      have : (π : ℂ) * (s - 2 * k) = 0 := by linear_combination 2 * hk
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hπ
      · linear_combination h
    have hk0 : k = 0 := by
      have := congrArg Complex.re hs
      simp [h0] at this
      exact_mod_cast this
    rw [hs, hk0]; simp
  · rw [zf_of_ne h1s]
    refine mul_ne_zero (by rw [show 1 - s - 1 = -s by ring]; exact neg_ne_zero.2 hs0) ?_
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hre1])

theorem zf_nz_one_le {s : ℂ} (h : 1 ≤ s.re) : zetaF s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; rw [zf_one]; exact one_ne_zero
  rw [zf_of_ne hs1]
  exact mul_ne_zero (sub_ne_zero.2 hs1) (riemannZeta_ne_zero_of_one_le_re h)

theorem solution :
    zetaF 1 = 1 ∧ Differentiable ℂ zetaF ∧
    (∀ w : ℂ, w ≠ 0 → w.re ≤ 1 / 4 → zetaF w = (w - 1) * (2 * (2 * π) ^ (-(1 - w)) *
      Complex.Gamma (1 - w) * Complex.sin (π * w / 2) * (zetaF (1 - w) / (-w)))) ∧
    (∀ s : ℂ, s.re = 0 → zetaF s ≠ 0) ∧
    (∀ s : ℂ, 1 ≤ s.re → zetaF s ≠ 0) ∧
    (∀ s : ℂ, s ≠ 1 → zetaF s = (s - 1) * riemannZeta s) :=
  ⟨zf_one, d_zetaF, (fun w hw0 hre => zetaF_left_eq_b hw0 hre),
    (fun s h => zf_nz_re_zero h), (fun s h => zf_nz_one_le h), (fun s hs => zf_of_ne hs)⟩
