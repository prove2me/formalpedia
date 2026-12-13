-- Prove2me | solution 1 for ElliottHalberstam.exists_le_norm_LSeries_of_siegel
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:03.850317+00:00
-- url     : https://prove2.me/submissions/a0bfb2ae-6a50-47dc-a4c8-76e7c82fa05c

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
import Theorems.hex_c8.hex_8d.Thm_ElliottHalberstam_exists_le_norm_LSeries_of_sq_ne_one
import Theorems.hex_8f.hex_7a.Thm_ElliottHalberstam_exists_le_norm_LSeries_of_sq_eq_one
import Theorems.hex_b2.hex_fb.Thm_ElliottHalberstam_exists_norm_LFunction_one_sub_le

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (hS : SiegelStatement) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → s.re - 1 ≤ c * (q : ℝ) ^ (-ε) →
      c * (s.re - 1) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (-ε) / (1 + Real.log (q * ‖s‖))
        ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_le_norm_LSeries_of_sq_ne_one
  obtain ⟨c₂, hc₂, h₂⟩ := exists_le_norm_LSeries_of_sq_eq_one
  obtain ⟨CL, hCL, hL⟩ := exists_norm_LFunction_one_sub_le
  obtain ⟨c₀, hc₀, h₀⟩ := hS (ε / 2) (by linarith)
  obtain ⟨K, hK, hKb⟩ := exists_polylog_le_rpow (B := 2) (δ := ε / 2) (by norm_num) (by linarith)
  set c₀' : ℝ := min c₀ 1 with hc₀'
  have hc₀'0 : 0 < c₀' := lt_min hc₀ one_pos
  have hc₀'1 : c₀' ≤ 1 := min_le_right _ _
  set K' : ℝ := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  set ρ : ℝ := c₀' / (4 * CL * K') with hρ
  have hCL0 : 0 < CL := by linarith
  have hK'0 : 0 < K' := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    have : 1 ≤ CL * K' := one_le_mul_of_one_le_of_one_le hCL hK'1
    rw [hρ, div_le_one (by positivity)]; linarith
  have hρeq : 4 * ρ * CL * K' = c₀' := by rw [hρ]; field_simp
  set c : ℝ := min c₁ (min (c₂ * ρ) (min (c₀' / 2) ρ)) with hc
  have hc0 : 0 < c := by
    rw [hc]; exact lt_min hc₁ (lt_min (by positivity) (lt_min (by positivity) hρ0))
  have hcc₁ : c ≤ c₁ := min_le_left _ _
  have hcc₂ : c ≤ c₂ * ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hcc₀ : c ≤ c₀' / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcρ : c ≤ ρ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, hc0, fun q _ χ hχ s hs hs2 hsc ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hlog0 : 0 ≤ Real.log (q * ‖s‖) := Real.log_nonneg (by nlinarith)
  set T : ℝ := 1 + Real.log (q * ‖s‖) with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hT0 : 0 < T := by linarith
  set X : ℝ := (s.re - 1) ^ (3 / 4 : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos (by linarith) _
  have hX1 : X ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  set Qh : ℝ := (q : ℝ) ^ (-(ε / 2)) with hQh
  set Q : ℝ := (q : ℝ) ^ (-ε) with hQ
  have hQh0 : 0 < Qh := Real.rpow_pos_of_pos hq0 _
  have hQh1 : Qh ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
  have hQeq : Q = Qh * Qh := by
    rw [hQ, hQh, ← Real.rpow_add hq0]; congr 1; ring
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 _
  have hQQh : Q ≤ Qh := by rw [hQeq]; exact mul_le_of_le_one_left hQh0.le hQh1
  have hQ1 : Q ≤ 1 := hQQh.trans hQh1
  have hρQ1 : ρ * Q ≤ 1 := mul_le_one₀ hρ1 hQ0.le hQ1
  by_cases hχ2 : χ ^ 2 = 1
  · by_cases ht : ρ * Q ≤ |s.im|
    · -- away from the real axis
      have h := h₂ q χ hχ2 s hs hs2 (ρ * Q) (by positivity) hρQ1 ht
      refine le_trans ?_ h
      refine div_le_div_of_nonneg_right ?_ hT0.le
      calc c * X * Q ≤ (c₂ * ρ) * X * Q :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc₂ hX0.le) hQ0.le
        _ = c₂ * X * (ρ * Q) := by ring
    · -- near the real axis
      rw [not_le] at ht
      have him : |s.im| ≤ 1 := by linarith
      have hLip := hL q χ hχ s hs hs2 him
      have hSieg := h₀ q χ hχ hχ2
      rw [← hQh] at hSieg
      have hs1 : ‖s - 1‖ ≤ 2 * ρ * Q := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h1
        rw [abs_of_pos (by linarith)] at h1
        have : c * Q ≤ ρ * Q := mul_le_mul_of_nonneg_right hcρ hQ0.le
        linarith
      set G : ℝ := (q : ℝ) ^ (ε / 2) with hG
      have hG0 : 0 < G := Real.rpow_pos_of_pos hq0 _
      have hGQh : G * Qh = 1 := by
        rw [hG, hQh, ← Real.rpow_add hq0]; simp
      have hlogsq : (1 + Real.log q) ^ 2 ≤ K' * G := by
        have h := hKb q hq1
        rw [Real.rpow_two] at h
        have hl := Real.log_nonneg hq1
        calc (1 + Real.log q) ^ 2 ≤ (2 + Real.log q) ^ 2 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ ≤ K * G := h
          _ ≤ K' * G := mul_le_mul_of_nonneg_right (le_max_left _ _) hG0.le
      have hD : ‖LSeries (fun n : ℕ ↦ χ n) s - DirichletCharacter.LFunction χ 1‖
          ≤ c₀' * Qh / 2 := by
        calc _ ≤ CL * ‖s - 1‖ * (1 + Real.log q) ^ 2 := hLip
          _ ≤ CL * (2 * ρ * Q) * (K' * G) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hs1 hCL0.le) hlogsq (by positivity)
                (by positivity)
          _ = (4 * ρ * CL * K') * (Qh * (G * Qh)) / 2 := by rw [hQeq]; ring
          _ = c₀' * Qh / 2 := by rw [hρeq, hGQh, mul_one]
      have hrev : ‖DirichletCharacter.LFunction χ 1‖
          - ‖LSeries (fun n : ℕ ↦ χ n) s - DirichletCharacter.LFunction χ 1‖
          ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
        have := norm_sub_norm_le (DirichletCharacter.LFunction χ 1) (LSeries (fun n : ℕ ↦ χ n) s)
        rw [norm_sub_rev] at this
        linarith
      have hc₀Qh : c₀' * Qh ≤ c₀ * Qh := mul_le_mul_of_nonneg_right (min_le_left _ _) hQh0.le
      have hlow : c₀' * Qh / 2 ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by linarith
      refine le_trans ?_ hlow
      rw [div_le_iff₀ hT0]
      have h1 : c * X * Q ≤ c₀' / 2 * Qh := by
        calc c * X * Q ≤ c₀' / 2 * 1 * Qh :=
              mul_le_mul (mul_le_mul hcc₀ hX1 hX0.le (by positivity)) hQQh hQ0.le (by positivity)
          _ = c₀' / 2 * Qh := by ring
      have h2 : c₀' * Qh / 2 ≤ c₀' * Qh / 2 * T := by
        have : 0 ≤ c₀' * Qh / 2 := by positivity
        exact le_mul_of_one_le_right this hT1
      linarith
  · have h := h₁ q χ hχ2 s hs hs2
    refine le_trans ?_ h
    refine div_le_div_of_nonneg_right ?_ hT0.le
    calc c * X * Q ≤ c₁ * X * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcc₁ hX0.le) hQ1 hQ0.le (by positivity)
      _ = c₁ * X := mul_one _
