-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.all_N_chebyshev_monotone_rearrangement_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:41:50.122997+00:00
-- url     : https://prove2.me/submissions/80be6e74-7537-4b2d-95f4-c29e9db9e934

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_ee.hex_63.Thm_ShapiroKaramataAczelVascGeometry_sumPairs_nonneg

open ShapiroKaramataAczelVascGeometry

theorem solution (a b : Nat → Int) (N : Nat) :
    (N : Int) * sum1 (fun i => a i * b i) N - sum1 a N * sum1 b N
      = sumPairs (fun i j => (a i - a j) * (b i - b j)) N ∧
    ((∀ i j, 1 ≤ i → i < j → j ≤ N → 0 ≤ (a i - a j) * (b i - b j)) →
      sum1 a N * sum1 b N ≤ (N : Int) * sum1 (fun i => a i * b i) N) ∧
    ((∀ i j, 1 ≤ i → i < j → j ≤ N → (a i - a j) * (b i - b j) ≤ 0) →
      (N : Int) * sum1 (fun i => a i * b i) N ≤ sum1 a N * sum1 b N) := by
  have hid : ∀ m : Nat,
      (m : Int) * sum1 (fun i => a i * b i) m - sum1 a m * sum1 b m
        = sumPairs (fun i j => (a i - a j) * (b i - b j)) m := by
    intro m
    induction m with
    | zero => simp [sum1, sumPairs]
    | succ r ihr =>
      rw [sum1, sum1, sum1, sumPairs, ← ihr]
      have hline : ∀ (u v : Int) (k : Nat),
          sum1 (fun i => (a i - u) * (b i - v)) k
            = sum1 (fun i => a i * b i) k - v * sum1 a k - u * sum1 b k + (k : Int) * u * v := by
        intro u v k
        induction k with
        | zero => simp [sum1]
        | succ t iht =>
          rw [sum1, sum1, sum1, sum1, iht]
          have hc : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
          rw [hc]; grind
      have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [hline (a (r + 1)) (b (r + 1)) r, hcast]; grind
  refine ⟨hid N, ?_, ?_⟩
  · intro hpos
    have hnn := sumPairs_nonneg N hpos
    have h := hid N; omega
  · intro hneg
    have hnn : 0 ≤ sumPairs (fun i j => -((a i - a j) * (b i - b j))) N :=
      sumPairs_nonneg N (fun i j hi hij hj => by have := hneg i j hi hij hj; omega)
    have hflip : ∀ m : Nat, sumPairs (fun i j => -((a i - a j) * (b i - b j))) m
        = -sumPairs (fun i j => (a i - a j) * (b i - b j)) m := by
      intro m
      induction m with
      | zero => simp [sumPairs]
      | succ r ihr =>
        rw [sumPairs, sumPairs, ihr]
        have hf : ∀ k : Nat, sum1 (fun i => -((a i - a (r + 1)) * (b i - b (r + 1)))) k
            = -sum1 (fun i => (a i - a (r + 1)) * (b i - b (r + 1))) k := by
          intro k
          induction k with
          | zero => simp [sum1]
          | succ t iht => rw [sum1, sum1, iht]; omega
        rw [hf r]; omega
    have h := hid N
    rw [hflip N] at hnn; omega
