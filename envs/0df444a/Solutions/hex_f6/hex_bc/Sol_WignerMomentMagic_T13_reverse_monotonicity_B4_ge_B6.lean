-- Prove2me | solution 1 for WignerMomentMagic.T13_reverse_monotonicity_B4_ge_B6
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:49.691971+00:00
-- url     : https://prove2.me/submissions/bf7c25f6-a947-4b51-b271-c51d1e44d706

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Mathlib.Tactic

open WignerMomentMagic

def aSS (w f g : ℤ → ℤ) (xs : List ℤ) : ℤ := (xs.map (fun x => w x * f x * g x)).sum

theorem aL1 (w f g : ℤ → ℤ) (hw : ∀ x, 0 ≤ w x) (a b : ℤ) (xs : List ℤ) :
    0 ≤ a ^ 2 * aSS w g g xs + b ^ 2 * aSS w f f xs - 2 * a * b * aSS w f g xs := by
  induction xs with
  | nil => simp [aSS]
  | cons x xs ih =>
    simp only [aSS, List.map_cons, List.sum_cons] at ih ⊢
    nlinarith [mul_nonneg (hw x) (sq_nonneg (a * g x - b * f x))]

theorem aCS (w f g : ℤ → ℤ) (hw : ∀ x, 0 ≤ w x) (xs : List ℤ) :
    aSS w f g xs ^ 2 ≤ aSS w f f xs * aSS w g g xs := by
  induction xs with
  | nil => simp [aSS]
  | cons x xs ih =>
    have h1 := aL1 w f g hw (f x) (g x) xs
    simp only [aSS, List.map_cons, List.sum_cons] at ih h1 ⊢
    nlinarith [mul_nonneg (hw x) h1, hw x]

theorem aipow (x : ℤ) (k : ℕ) : ipowInt x k = x ^ k := by
  induction k with
  | zero => simp [ipowInt]
  | succ k ih => simp [ipowInt, ih, pow_succ]; ring

theorem asumPow (k : ℕ) (xs : List ℤ) : sumPow k xs = (xs.map (fun x => x ^ k)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumPow, ih, aipow]

theorem asumAbs (xs : List ℤ) : sumAbs xs = (xs.map (fun x => |x|)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumAbs, ih, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [abs_of_neg h]
    · rw [abs_of_nonneg (not_lt.mp h)]

theorem aT13 (xs : List ℤ) : sumPow 4 xs * sumPow 4 xs ≤ sumPow 2 xs * sumPow 6 xs := by
  have h := aCS (fun _ => 1) (fun x => x) (fun x => x ^ 3) (fun _ => zero_le_one) xs
  have e1 : aSS (fun _ => 1) (fun x => x) (fun x => x ^ 3) xs = sumPow 4 xs := by
    rw [asumPow, aSS]; congr 1; apply List.map_congr_left; intro x _; ring
  have e2 : aSS (fun _ => 1) (fun x => x) (fun x => x) xs = sumPow 2 xs := by
    rw [asumPow, aSS]; congr 1; apply List.map_congr_left; intro x _; ring
  have e3 : aSS (fun _ => 1) (fun x => x ^ 3) (fun x => x ^ 3) xs = sumPow 6 xs := by
    rw [asumPow, aSS]; congr 1; apply List.map_congr_left; intro x _; ring
  rw [e1, e2, e3] at h; nlinarith [h]

theorem solution (xs : List Int) :
    sumPow 4 xs * sumPow 4 xs ≤ sumPow 2 xs * sumPow 6 xs := by 
  exact aT13 xs
