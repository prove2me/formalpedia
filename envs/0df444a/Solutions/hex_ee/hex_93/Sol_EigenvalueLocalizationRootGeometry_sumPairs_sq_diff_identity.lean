-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.sumPairs_sq_diff_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:06:24.49184+00:00
-- url     : https://prove2.me/submissions/c65e4ba0-0989-47cc-84f6-2d4e4772bc0d

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution (x : Nat → Int) :
    ∀ n : Nat, sumPairs (fun i j => (x i - x j) ^ 2) n = (n : Int) * sum1 (fun i => x i ^ 2) n - (sum1 x n) ^ 2
  | 0 => by simp [sumPairs, sum1]
  | r + 1 => by
    have ih := solution x r
    have hline : sum1 (fun i => (x i - x (r + 1)) ^ 2) r
        = sum1 (fun i => x i ^ 2) r - 2 * x (r + 1) * sum1 x r + (r : Int) * x (r + 1) ^ 2 := by
      have hgen : ∀ (c : Int) (m : Nat),
          sum1 (fun i => (x i - c) ^ 2) m = sum1 (fun i => x i ^ 2) m - 2 * c * sum1 x m + (m : Int) * c ^ 2 := by
        intro c m
        induction m with
        | zero => simp [sum1]
        | succ t iht =>
          rw [sum1, sum1, sum1, iht]
          have hcast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
          rw [hcast]; grind
      exact hgen (x (r + 1)) r
    rw [sumPairs, ih, hline, sum1, sum1]
    have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
    rw [hcast]; grind
