-- Prove2me | solution 1 for Kakeya.sum_fin_dist_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:03:42.360016+00:00
-- url     : https://prove2.me/submissions/4088812b-e952-4e5e-a6ce-d2401ebdc8e0

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib
import Theorems.hex_cd.hex_15.Thm_Kakeya_sum_Ico_f_sub_le
import Theorems.hex_06.hex_d4.Thm_Kakeya_sum_range_f_sub_le

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

open Kakeya



lemma solution {N : ℕ} (i : Fin N) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc 1 N, 0 ≤ f k) :
    ∑ j : Fin N, f (Nat.dist (j : ℕ) (i : ℕ)) ≤ f 0 + 2 * ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (Nat.dist j (i : ℕ))) N]
  have hsplit : Finset.range N =
      insert (i : ℕ) (Finset.range (i : ℕ) ∪ Finset.Ico ((i : ℕ) + 1) N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert]
    omega
  have hni : (i : ℕ) ∉ Finset.range (i : ℕ) ∪ Finset.Ico ((i : ℕ) + 1) N := by
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (i : ℕ)) (Finset.Ico ((i : ℕ) + 1) N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range] at hk1
    simp only [Finset.mem_Ico] at hk2
    omega
  rw [hsplit, Finset.sum_insert hni, Finset.sum_union hdisj, Nat.dist_self]
  have hleft : ∑ j ∈ Finset.range (i : ℕ), f (Nat.dist j (i : ℕ)) ≤ ∑ k ∈ Finset.Icc 1 N, f k := by
    have he : ∑ j ∈ Finset.range (i : ℕ), f (Nat.dist j (i : ℕ))
        = ∑ j ∈ Finset.range (i : ℕ), f ((i : ℕ) - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [Nat.dist_eq_sub_of_le (le_of_lt hj)]
    rw [he]
    exact sum_range_f_sub_le i.isLt.le f hf
  have hright : ∑ j ∈ Finset.Ico ((i : ℕ) + 1) N, f (Nat.dist j (i : ℕ))
      ≤ ∑ k ∈ Finset.Icc 1 N, f k := by
    have he : ∑ j ∈ Finset.Ico ((i : ℕ) + 1) N, f (Nat.dist j (i : ℕ))
        = ∑ j ∈ Finset.Ico ((i : ℕ) + 1) N, f (j - (i : ℕ)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hj.1)]
    rw [he]
    exact sum_Ico_f_sub_le (i : ℕ) N f hf
  linarith
