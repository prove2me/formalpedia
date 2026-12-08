-- Prove2me | solution 1 for MindUploadResources.periodic_link_exact_carry
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:51:13.773703+00:00
-- url     : https://prove2.me/submissions/7f35d3cd-e2bd-4ae8-9808-230ab508bebe

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

def runLink (q : ℤ) (loads : List ℤ) : ℤ :=
  loads.foldl (fun b x => max 0 (b + x)) q

lemma runLink_cons_aux (q x : ℤ) (xs : List ℤ) :
    runLink q (x :: xs) = runLink (max 0 (q + x)) xs := rfl

lemma runLink_nonneg_of_nonneg_aux (loads : List ℤ) (q : ℤ) (hq : 0 ≤ q) :
    0 ≤ runLink q loads := by
  induction loads generalizing q with
  | nil => exact hq
  | cons x xs ih =>
    rw [runLink_cons_aux]
    exact ih _ (le_max_left 0 (q + x))

lemma runLink_eq_max_aux (loads : List ℤ) (q : ℤ) (hq : 0 ≤ q) :
    runLink q loads = max (runLink 0 loads) (q + loads.sum) := by
  induction loads generalizing q with
  | nil =>
    simp [runLink, max_eq_right hq]
  | cons x xs ih =>
    have h1 := ih (q := max 0 (q + x)) (le_max_left 0 (q + x))
    have h2 := ih (q := max 0 (0 + x)) (le_max_left 0 (0 + x))
    rw [runLink_cons_aux, h1]
    have h0 : runLink 0 (x :: xs) = max (runLink 0 xs) (max 0 x + xs.sum) := by
      rw [runLink_cons_aux]
      simpa using h2
    rw [h0, List.sum_cons]
    omega

theorem solution (period : List ℤ) (k : ℕ) :
    ((fun q => runLink q period)^[k + 1] 0) =
      runLink 0 period + (k : ℤ) * max 0 period.sum := by
  set B := runLink 0 period with hB
  set S := period.sum with hS
  have hBnn : 0 ≤ B := runLink_nonneg_of_nonneg_aux period 0 le_rfl
  have hMnn : 0 ≤ max 0 S := le_max_left 0 S
  induction k with
  | zero =>
    simp [hB]
  | succ k ih =>
    have harg : 0 ≤ B + (k : ℤ) * max 0 S := by
      have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      have : 0 ≤ (k : ℤ) * max 0 S := mul_nonneg hk hMnn
      linarith
    have hstep : (fun q => runLink q period)^[k + 1 + 1] 0
        = runLink (B + (k : ℤ) * max 0 S) period := by
      rw [Function.iterate_succ_apply', ih]
    rw [hstep, runLink_eq_max_aux period _ harg, ← hB, ← hS]
    push_cast
    by_cases hSle : S ≤ 0
    · have hM : max 0 S = 0 := max_eq_left hSle
      rw [hM]
      omega
    · have hSpos : 0 < S := lt_of_not_ge hSle
      have hM : max 0 S = S := max_eq_right (le_of_lt hSpos)
      rw [hM]
      have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      have hexpand : ((k : ℤ) + 1) * S = (k : ℤ) * S + S := by ring
      have hf : 0 ≤ (k : ℤ) * S := mul_nonneg hk (le_of_lt hSpos)
      omega
