-- Prove2me | solution 1 for LefebvreVariations.shapley_game_unique_nash
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:51:28.761957+00:00
-- url     : https://prove2.me/submissions/6806a2f3-f9aa-4203-aa72-eed2f93ab95e

import Mathlib

theorem solution (x y : Fin 3 → ℝ) :
    ((∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
      (∀ k, ∑ j, (if k = j then (1 : ℝ) else 0) * y j ≤
        ∑ i, ∑ j, x i * (if i = j then (1 : ℝ) else 0) * y j) ∧
      (∀ l, ∑ i, x i * (if l = i + 1 then (1 : ℝ) else 0) ≤
        ∑ i, ∑ j, x i * (if j = i + 1 then (1 : ℝ) else 0) * y j)) ↔
    (x = fun _ => 1 / 3) ∧ (y = fun _ => 1 / 3) := by
  constructor
  · rintro ⟨hx, hsx, hy, hsy, hk, hl⟩
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
    have k0 := hk 0; have k1 := hk 1; have k2 := hk 2
    have l0 := hl 0; have l1 := hl 1; have l2 := hl 2
    have h01 : (0 + 1 : Fin 3) = 1 := rfl
    have h11 : (1 + 1 : Fin 3) = 2 := rfl
    have h21 : (2 + 1 : Fin 3) = 0 := rfl
    simp only [Fin.sum_univ_three, h01, h11, h21] at hsx hsy k0 k1 k2 l0 l1 l2
    simp at k0 k1 k2 l0 l1 l2
    -- u = x0 y0 + x1 y1 + x2 y2, v = x0 y1 + x1 y2 + x2 y0
    set u := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 with hu
    set v := x 0 * y 1 + x 1 * y 2 + x 2 * y 0 with hv
    have hu3 : 1 ≤ 3 * u := by linarith
    have hv3 : 1 ≤ 3 * v := by linarith
    have a0 := mul_nonneg hx0 (sub_nonneg.2 k0)
    have a1 := mul_nonneg hx1 (sub_nonneg.2 k1)
    have a2 := mul_nonneg hx2 (sub_nonneg.2 k2)
    have b0 := mul_nonneg hy1 (sub_nonneg.2 l1)
    have b1 := mul_nonneg hy2 (sub_nonneg.2 l2)
    have b2 := mul_nonneg hy0 (sub_nonneg.2 l0)
    have S : x 0 * (u - y 0) + x 1 * (u - y 1) + x 2 * (u - y 2) = 0 := by
      linear_combination u * hsx - hu
    have T : y 1 * (v - x 0) + y 2 * (v - x 1) + y 0 * (v - x 2) = 0 := by
      linear_combination v * hsy - hv
    have e0 : x 0 * (u - y 0) = 0 := by linarith
    have e1 : x 1 * (u - y 1) = 0 := by linarith
    have e2 : x 2 * (u - y 2) = 0 := by linarith
    have f0 : y 1 * (v - x 0) = 0 := by linarith
    have f1 : y 2 * (v - x 1) = 0 := by linarith
    have f2 : y 0 * (v - x 2) = 0 := by linarith
    have gy0 : y 0 = u := by
      by_contra h
      have c0 : x 0 = 0 := (mul_eq_zero.1 e0).resolve_right (by intro h'; exact h (by linarith))
      have d1 : y 1 = 0 := (mul_eq_zero.1 f0).resolve_right (by intro h'; linarith)
      have c1 : x 1 = 0 := (mul_eq_zero.1 e1).resolve_right (by intro h'; linarith)
      have d2 : y 2 = 0 := (mul_eq_zero.1 f1).resolve_right (by intro h'; linarith)
      have c2 : x 2 = 0 := (mul_eq_zero.1 e2).resolve_right (by intro h'; linarith)
      linarith
    have gy1 : y 1 = u := by
      by_contra h
      have c1 : x 1 = 0 := (mul_eq_zero.1 e1).resolve_right (by intro h'; exact h (by linarith))
      have d2 : y 2 = 0 := (mul_eq_zero.1 f1).resolve_right (by intro h'; linarith)
      have c2 : x 2 = 0 := (mul_eq_zero.1 e2).resolve_right (by intro h'; linarith)
      have d0 : y 0 = 0 := (mul_eq_zero.1 f2).resolve_right (by intro h'; linarith)
      have c0 : x 0 = 0 := (mul_eq_zero.1 e0).resolve_right (by intro h'; linarith)
      linarith
    have gy2 : y 2 = u := by
      by_contra h
      have c2 : x 2 = 0 := (mul_eq_zero.1 e2).resolve_right (by intro h'; exact h (by linarith))
      have d0 : y 0 = 0 := (mul_eq_zero.1 f2).resolve_right (by intro h'; linarith)
      have c0 : x 0 = 0 := (mul_eq_zero.1 e0).resolve_right (by intro h'; linarith)
      have d1 : y 1 = 0 := (mul_eq_zero.1 f0).resolve_right (by intro h'; linarith)
      have c1 : x 1 = 0 := (mul_eq_zero.1 e1).resolve_right (by intro h'; linarith)
      linarith
    have hu' : u = 1 / 3 := by linarith
    have gx0 : v - x 0 = 0 := (mul_eq_zero.1 f0).resolve_left (by linarith)
    have gx1 : v - x 1 = 0 := (mul_eq_zero.1 f1).resolve_left (by linarith)
    have gx2 : v - x 2 = 0 := (mul_eq_zero.1 f2).resolve_left (by linarith)
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith
  · rintro ⟨rfl, rfl⟩
    have h01 : (0 + 1 : Fin 3) = 1 := rfl
    have h11 : (1 + 1 : Fin 3) = 2 := rfl
    have h21 : (2 + 1 : Fin 3) = 0 := rfl
    refine ⟨fun _ => by norm_num, by simp only [Fin.sum_univ_three]; norm_num,
      fun _ => by norm_num, by simp only [Fin.sum_univ_three]; norm_num, ?_, ?_⟩
    · intro k; fin_cases k <;> simp
    · intro l; fin_cases l <;> simp only [Fin.sum_univ_three, h01, h11, h21] <;> simp <;> norm_num
