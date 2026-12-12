-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.all_N_weighted_cauchy_schwarz_lagrange
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:15:59.698294+00:00
-- url     : https://prove2.me/submissions/08da433a-c294-41da-aaf2-1a19b0ca04ee

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int
import Theorems.hex_ee.hex_63.Thm_ShapiroKaramataAczelVascGeometry_sumPairs_nonneg

open ShapiroKaramataAczelVascGeometry

theorem solution (u v : Nat → Int) (N : Nat) :
    sum1 (fun i => u i ^ 2) N * sum1 (fun i => v i ^ 2) N - (sum1 (fun i => u i * v i) N) ^ 2
      = sumPairs (fun i j => (u i * v j - u j * v i) ^ 2) N ∧
    (sum1 (fun i => u i * v i) N) ^ 2
      ≤ sum1 (fun i => u i ^ 2) N * sum1 (fun i => v i ^ 2) N := by
  have hid : ∀ m : Nat,
      sum1 (fun i => u i ^ 2) m * sum1 (fun i => v i ^ 2) m - (sum1 (fun i => u i * v i) m) ^ 2
        = sumPairs (fun i j => (u i * v j - u j * v i) ^ 2) m := by
    intro m
    induction m with
    | zero => simp [sum1, sumPairs]
    | succ r ihr =>
      rw [sum1, sum1, sum1, sumPairs, ← ihr]
      have hline : ∀ (a b : Int) (k : Nat),
          sum1 (fun i => (u i * b - a * v i) ^ 2) k
            = b ^ 2 * sum1 (fun i => u i ^ 2) k - 2 * a * b * sum1 (fun i => u i * v i) k
              + a ^ 2 * sum1 (fun i => v i ^ 2) k := by
        intro a b k
        induction k with
        | zero => simp [sum1]
        | succ t iht => rw [sum1, sum1, sum1, sum1, iht]; grind
      rw [hline (u (r + 1)) (v (r + 1)) r]; grind
  have hnn : 0 ≤ sumPairs (fun i j => (u i * v j - u j * v i) ^ 2) N :=
    sumPairs_nonneg N (fun i j _ _ _ => sq_nonneg_int _)
  exact ⟨hid N, by have h := hid N; omega⟩
