-- Prove2me | solution 1 for DerivativeChainPrivate.gauss_radau_divided_difference_bound
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-28T16:43:47.436572+00:00
-- url     : https://prove2.me/submissions/37667dd9-fe96-4a37-b534-1fd494affd9f

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem solution {n : ℕ}
    (r : Fin n → ℝ) (B V x : ℝ)
    (hn : 0 < n) (hB : 0 < B) (hV : 0 ≤ V) (hx : B < x)
    (hmean : ∑ i : Fin n, r i = 0)
    (hvar : ∑ i : Fin n, (r i) ^ 2 = (n : ℝ) * V)
    (hupper : ∀ i, r i ≤ B) :
    (1 / (n : ℝ)) * ∑ i : Fin n, (1 / (x - r i)) ≤
      (x - B + V / B) / ((x - B) * (x + V / B)) := by
  set c : ℝ := V / B with hc_def
  have hc : 0 ≤ c := div_nonneg hV hB.le
  have hxB : 0 < x - B := sub_pos.mpr hx
  have hxc : 0 < x + c := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpoint : ∀ i : Fin n,
      1 / (x - r i) ≤
        1 / (x + c) + (r i + c) / (x + c) ^ 2 + (r i + c) ^ 2 / ((x + c) ^ 2 * (x - B)) := by
    intro i
    have hxr : 0 < x - r i := by linarith [hupper i]
    have hBr : 0 ≤ B - r i := sub_nonneg.mpr (hupper i)
    have hdiff :
        (1 / (x + c) + (r i + c) / (x + c) ^ 2 + (r i + c) ^ 2 / ((x + c) ^ 2 * (x - B))) -
          1 / (x - r i) =
          (r i + c) ^ 2 * (B - r i) / ((x + c) ^ 2 * (x - B) * (x - r i)) := by
      field_simp
      ring
    have hnonneg :
        0 ≤ (r i + c) ^ 2 * (B - r i) / ((x + c) ^ 2 * (x - B) * (x - r i)) := by
      positivity
    linarith
  have hsum : ∑ i : Fin n, (1 / (x - r i)) ≤
      ∑ i : Fin n,
        (1 / (x + c) + (r i + c) / (x + c) ^ 2 + (r i + c) ^ 2 / ((x + c) ^ 2 * (x - B))) :=
    Finset.sum_le_sum (fun i _ => hpoint i)
  have hsum_rc : ∑ i : Fin n, (r i + c) = (n : ℝ) * c := by
    simp [Finset.sum_add_distrib, hmean]
  have hsum_rc2 : ∑ i : Fin n, (r i + c) ^ 2 = (n : ℝ) * (V + c ^ 2) := by
    have hexp : ∀ i : Fin n, (r i + c) ^ 2 = (r i) ^ 2 + 2 * c * r i + c ^ 2 := by
      intro i; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, hvar]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hrhs_sum :
      ∑ i : Fin n,
        (1 / (x + c) + (r i + c) / (x + c) ^ 2 + (r i + c) ^ 2 / ((x + c) ^ 2 * (x - B))) =
      (n : ℝ) * ((x - B + c) / ((x - B) * (x + c))) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_rc, hsum_rc2]
    have hV_eq : V = B * c := by
      rw [hc_def]
      field_simp
    rw [hV_eq]
    field_simp
    ring
  rw [hrhs_sum] at hsum
  calc
    (1 / (n : ℝ)) * ∑ i : Fin n, (1 / (x - r i))
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * ((x - B + c) / ((x - B) * (x + c)))) := by
          gcongr
    _ = (x - B + c) / ((x - B) * (x + c)) := by
          field_simp

