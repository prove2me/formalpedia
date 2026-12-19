-- Prove2me | solution 1 for ChoresWMMS.alpha_star_unique_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:56:17.62702+00:00
-- url     : https://prove2.me/submissions/f8c6869c-e956-4d0f-ba31-c56f469c6d15

import Theorems.hex_19.hex_f9.Thm_ChoresWMMS_alpha_star_minimum
import Theorems.hex_12.hex_3f.Thm_ChoresWMMS_alpha_fixed_rho_minimum
import Theorems.hex_5a.hex_59.Thm_ChoresWMMS_reduced_alpha_minimizer

open Real

namespace ChoresWMMS.AUM

noncomputable def α (ρ r : ℝ) : ℝ := ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)

noncomputable def h (x : ℝ) : ℝ := (1 + x) * Real.exp ((2 + Real.log x) / x - 1)

/-- For `ρ ≥ e`, `α(ρ, r) ≥ ρ + e`. -/
lemma alpha_large {ρ r : ℝ} (h1 : Real.exp 1 ≤ ρ) (h2 : ρ < r) : ρ + Real.exp 1 ≤ α ρ r := by
  have he : 1 < Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have hρ0 : 0 < ρ := by linarith
  have hlρ : 1 ≤ Real.log ρ := by rw [Real.le_log_iff_exp_le hρ0]; exact h1
  set x := r / ρ with hx
  have hx1 : 1 < x := by rw [hx, lt_div_iff₀ hρ0]; linarith
  have hx0 : 0 < x := by linarith
  have hr : r = ρ * x := by rw [hx]; field_simp
  have hk : 0 < (1 + Real.log ρ) * x - 1 := by nlinarith
  have e2 : (1 + Real.log ρ) / ρ - 1 / r = ((1 + Real.log ρ) * x - 1) / (ρ * x) := by
    rw [hr]; field_simp
  have hβ : (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)
      = ρ * (x * (1 + Real.log x) / ((1 + Real.log ρ) * x - 1)) := by
    rw [e2, ← hx]; field_simp
  -- x(1+ln x) ≥ ((1+lnρ)x - 1)/lnρ
  have hxl : x - 1 ≤ x * Real.log x := by
    have := Real.one_sub_inv_le_log_of_pos hx0
    have e : x * (1 - x⁻¹) = x - 1 := by field_simp
    nlinarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hg : 1 / Real.log ρ ≤ x * (1 + Real.log x) / ((1 + Real.log ρ) * x - 1) := by
    rw [div_le_div_iff₀ (by linarith) hk]
    nlinarith [mul_le_mul_of_nonneg_left hlρ (mul_nonneg hx0.le hlogx)]
  -- ρ / log ρ ≥ e
  have hρe : Real.exp 1 ≤ ρ * (1 / Real.log ρ) := by
    have hl : Real.log (ρ / Real.exp 1) ≤ ρ / Real.exp 1 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hρ0 (Real.exp_pos 1))
    rw [Real.log_div hρ0.ne' (Real.exp_pos 1).ne', Real.log_exp] at hl
    have hl' : Real.log ρ ≤ ρ / Real.exp 1 := by linarith
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    rw [le_div_iff₀ (Real.exp_pos 1)] at hl'
    linarith
  unfold α
  rw [hβ]
  have := mul_le_mul_of_nonneg_left hg hρ0.le
  linarith

lemma alpha_ray {ρ x : ℝ} (hρ : 1 < ρ) (hx : 1 < x) :
    α ρ (ρ * x) = ρ * (1 + x * (1 + Real.log x) / ((1 + Real.log ρ) * x - 1)) := by
  have hρ0 : ρ ≠ 0 := by linarith
  have hx0' : x ≠ 0 := by linarith
  have hl := Real.log_pos hρ
  have hk : (1 + Real.log ρ) * x - 1 ≠ 0 := by nlinarith
  have e1 : ρ * x / ρ = x := by field_simp
  have e2 : (1 + Real.log ρ) / ρ - 1 / (ρ * x) = ((1 + Real.log ρ) * x - 1) / (ρ * x) := by
    field_simp
  unfold α
  rw [e1, e2]
  field_simp

lemma strict_ray {ℓ x x0 : ℝ} (hℓ : 1 < ℓ) (hx : 1 < x) (hx0 : 1 < x0)
    (hc : x0 * ℓ = 2 + Real.log x0) (hne : x ≠ x0) :
    x0 < x * (1 + Real.log x) / (ℓ * x - 1) := by
  have hxpos : 0 < x := by linarith
  have hx0pos : 0 < x0 := by linarith
  have hk : 0 < ℓ * x - 1 := by nlinarith
  have hy : 0 < x0 / x := div_pos hx0pos hxpos
  have hy1 : x0 / x ≠ 1 := by
    intro h; apply hne; field_simp at h; linarith
  have hlt := Real.log_lt_sub_one_of_pos hy hy1
  rw [Real.log_div hx0pos.ne' hxpos.ne'] at hlt
  -- x * (log x - log x0) > x - x0
  have hmul : x * (Real.log x0 - Real.log x) < x * (x0 / x - 1) := mul_lt_mul_of_pos_left hlt hxpos
  have e : x * (x0 / x - 1) = x0 - x := by field_simp
  rw [lt_div_iff₀ hk]
  nlinarith

end ChoresWMMS.AUM

open ChoresWMMS.AUM

theorem solution :
    ∃! p : ℝ × ℝ, 1 < p.1 ∧ p.1 < p.2 ∧
      ∀ ρ r : ℝ, 1 < ρ → ρ < r →
        p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2) ≤
          ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by
  obtain ⟨ρs, rs, h1, h2, hmin, hval, h32⟩ := ChoresWMMS.alpha_star_minimum
  obtain ⟨xs, hxs2, hxs3, hk, huniq, hhmin⟩ := ChoresWMMS.reduced_alpha_minimizer
  have hρs0 : 0 < ρs := by linarith
  have hxr : rs / ρs = xs := huniq _ (by rw [lt_div_iff₀ hρs0]; linarith) h32
  have hvs : α ρs rs = h xs := by
    show ρs + _ = _
    rw [hval, hxr]; rfl
  have h4 : h xs < h 4 := hhmin 4 (by norm_num) (by linarith)
  have h4le : h 4 ≤ 5 := by
    unfold h
    have hl4 : Real.log 4 ≤ 2 := by
      have h2' := Real.log_two_lt_d9
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have : (2 + Real.log 4) / 4 - 1 ≤ 0 := by linarith
    have := Real.exp_le_one_iff.mpr this
    nlinarith
  -- every minimizer is determined
  have key : ∀ ρ r : ℝ, 1 < ρ → ρ < r → α ρ r ≤ α ρs rs →
      ρ = Real.exp ((2 + Real.log xs) / xs - 1) ∧ r = ρ * xs := by
    intro ρ r hρ hρr hle
    have hge : α ρs rs ≤ α ρ r := hmin ρ r hρ hρr
    have heq : α ρ r = h xs := by rw [← hvs]; linarith
    have hρ0 : 0 < ρ := by linarith
    rcases lt_or_ge ρ (Real.exp 1) with hρe | hρe
    · obtain ⟨x0, hx01, hc, -, hv0, -⟩ := ChoresWMMS.alpha_fixed_rho_minimum ρ hρ hρe
      set x := r / ρ with hxdef
      have hx1 : 1 < x := by rw [hxdef, lt_div_iff₀ hρ0]; linarith
      have hr : r = ρ * x := by rw [hxdef]; field_simp
      have hρexp : ρ = Real.exp ((2 + Real.log x0) / x0 - 1) := by
        rw [← Real.exp_log hρ0]; congr 1
        have : (0:ℝ) < x0 := by linarith
        field_simp; linarith
      have hhx0 : h x0 = ρ * (1 + x0) := by unfold h; rw [← hρexp]; ring
      have hℓ : 1 < 1 + Real.log ρ := by have := Real.log_pos hρ; linarith
      have hxx0 : x = x0 := by
        by_contra hne
        have hs := strict_ray hℓ hx1 hx01 (by linarith [hc]) hne
        have hα : α ρ r = ρ * (1 + x * (1 + Real.log x) / ((1 + Real.log ρ) * x - 1)) := by
          rw [hr]; exact alpha_ray hρ hx1
        have : ρ * (1 + x0) < α ρ r := by rw [hα]; nlinarith
        have hm : h xs ≤ h x0 := by
          rcases eq_or_ne x0 xs with e | e
          · rw [e]
          · exact (hhmin x0 hx01 e).le
        linarith
      have hα0 : α ρ r = ρ * (1 + x0) := by
        rw [hr, hxx0]
        have := hv0
        unfold α
        exact this
      have hx0xs : x0 = xs := by
        by_contra hne
        have : h xs < h x0 := hhmin x0 hx01 hne
        linarith
      subst hx0xs
      exact ⟨hρexp, by rw [hr, hxx0]⟩
    · have hb := alpha_large hρe hρr
      have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
      linarith
  refine ⟨(ρs, rs), ⟨h1, h2, fun ρ r hρ hρr => hmin ρ r hρ hρr⟩, ?_⟩
  rintro ⟨ρ, r⟩ ⟨hρ, hρr, hpmin⟩
  have k1 := key ρ r hρ hρr (hpmin ρs rs h1 h2)
  have k2 := key ρs rs h1 h2 le_rfl
  simp only [Prod.mk.injEq]
  constructor
  · rw [k1.1, k2.1]
  · rw [k1.2, k2.2, k1.1, k2.1]
