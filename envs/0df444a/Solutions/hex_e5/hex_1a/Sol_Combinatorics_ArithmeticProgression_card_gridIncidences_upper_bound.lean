-- Prove2me | solution 1 for Combinatorics.ArithmeticProgression.card_gridIncidences_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:30.15264+00:00
-- url     : https://prove2.me/submissions/fb3d0f29-a760-48dd-a9d9-b432d5fc9a60

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
public import Theorems.hex_2d.hex_ed.Thm_Combinatorics_ArithmeticProgression_card_gridIncidences
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber
attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression
namespace Combinatorics.ArithmeticProgression
theorem _root_.solution (δ : ℝ) (hδ : 0 ≤ δ) (m n D : ℕ)
    (A : Finset ℕ) :
    (#(gridIncidences m n D A) : ℝ) ≤
      δ * m * #(grids m n D) + m * #(denseGrids δ m n D A) := by
  rw [card_gridIncidences, Nat.cast_sum]
  calc
    _ ≤ ∑ p ∈ grids m n D,
        (δ * m + if p ∈ denseGrids δ m n D A then (m : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hpdense : p ∈ denseGrids δ m n D A
      · rw [if_pos hpdense]
        apply le_add_of_nonneg_of_le (by positivity)
        change ((#((range m).filter fun i ↦ p.1 + i * p.2 ∈ A) : ℕ) : ℝ) ≤ m
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)
      · simp only [if_neg hpdense, add_zero]
        rw [denseGrids, Finset.mem_filter] at hpdense
        exact le_of_lt (not_le.mp fun h ↦ hpdense ⟨hp, h⟩)
    _ = δ * m * #(grids m n D) + m * #(denseGrids δ m n D A) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem, denseGrids,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
      ring
end Combinatorics.ArithmeticProgression
