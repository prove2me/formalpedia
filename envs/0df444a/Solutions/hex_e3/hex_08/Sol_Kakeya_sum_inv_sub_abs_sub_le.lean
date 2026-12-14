-- Prove2me | solution 1 for Kakeya.sum_inv_sub_abs_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:07:11.750961+00:00
-- url     : https://prove2.me/submissions/bfe877b5-8362-4190-8258-7b9f802f19be

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib
import Theorems.hex_b6.hex_2d.Thm_Kakeya_sum_Icc_sub_le
import Theorems.hex_eb.hex_e8.Thm_Kakeya_sum_fin_dist_le

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



/-- The `ℕ`-distance, cast to `ℝ`, is the absolute value of the difference. -/
lemma natCast_dist (j i : ℕ) : ((Nat.dist j i : ℕ) : ℝ) = |(j : ℝ) - (i : ℝ)| := by
  rcases le_total j i with h | h
  · have hR : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr hR), neg_sub]
  · have hR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr hR)]

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

open Kakeya



lemma solution {N : ℕ} (i : Fin N) :
    ∑ j : Fin N, (((N : ℝ) - |(j : ℝ) - (i : ℝ)|))⁻¹
      ≤ 3 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
  have hsub : ∀ k ∈ Finset.Icc 1 N, (0 : ℝ) ≤ ((N : ℝ) - (k : ℝ))⁻¹ := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have h2 : (k : ℝ) ≤ N := by exact_mod_cast hk.2
    exact inv_nonneg.mpr (by linarith)
  have h := sum_fin_dist_le i (fun k : ℕ => ((N : ℝ) - (k : ℝ))⁻¹) hsub
  have heq : ∑ j : Fin N, (((N : ℝ) - |(j : ℝ) - (i : ℝ)|))⁻¹
      = ∑ j : Fin N, (fun k : ℕ => ((N : ℝ) - (k : ℝ))⁻¹) (Nat.dist (j : ℕ) (i : ℕ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [natCast_dist]
  rw [heq]
  have hN : ((N : ℝ) - ((0 : ℕ) : ℝ))⁻¹ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
    have : ((N : ℝ) - ((0 : ℕ) : ℝ))⁻¹ = (N : ℝ)⁻¹ := by norm_num
    rw [this]
    exact Finset.single_le_sum (f := fun k : ℕ => (k : ℝ)⁻¹) (fun k _ => by positivity)
      (by have := i.isLt; simp only [Finset.mem_Icc]; omega)
  have hS2 := sum_Icc_sub_le N
  have hT : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ :=
    Finset.sum_nonneg (fun k _ => by positivity)
  linarith
