-- Prove2me | solution 1 for Annulus.sin_bound_of_mem_nbhdFam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:08.948135+00:00
-- url     : https://prove2.me/submissions/4a60f73b-0d21-4b9c-9136-c8949d349a4a

module
public import Definitions.hex_35.hex_3d.Def_PlanksLean_Overlap_Arm
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Theorems.hex_bf.hex_f5.Thm_Annulus_Plank_ang_le
public import Theorems.hex_78.hex_86.Thm_Annulus_Plank_ang_nonneg
public import Theorems.hex_07.hex_93.Thm_Annulus_Plank_sin_ang
public import Theorems.hex_1e.hex_d0.Thm_Annulus_abs_inner_J_triangle
public import Theorems.hex_09.hex_c7.Thm_Annulus_inner_J_comm_abs
public import Theorems.hex_68.hex_8a.Thm_Annulus_sin_le_two_sin


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {i j k : ι} (hk : k ∈ nbhdFam P i j) :
    |inner ℝ (J (P i).n) (P k).n| ≤ 3 * |inner ℝ (J (P i).n) (P j).n| ∧
    |inner ℝ (J (P j).n) (P k).n| ≤ 3 * |inner ℝ (J (P i).n) (P j).n| := by
  have hsβ := (P i).sin_ang (P j)
  have hs0 : 0 ≤ |inner ℝ (J (P i).n) (P j).n| := abs_nonneg _
  have hji : |inner ℝ (J (P j).n) (P i).n| = |inner ℝ (J (P i).n) (P j).n| :=
    inner_J_comm_abs _ _
  simp only [nbhdFam, mem_setOf_eq] at hk
  rcases min_lt_iff.1 hk with h | h
  · have h1 := sin_le_two_sin (Plank.ang_nonneg _ _) (Plank.ang_le _ _)
      (Plank.ang_le (P i) (P j)) h.le
    rw [Plank.sin_ang, hsβ, inner_J_comm_abs] at h1
    have h2 := abs_inner_J_triangle (P j).norm_n (P i).norm_n (P k).n (P k).norm_n
    constructor <;> linarith
  · have h1 := sin_le_two_sin (Plank.ang_nonneg _ _) (Plank.ang_le _ _)
      (Plank.ang_le (P i) (P j)) h.le
    rw [Plank.sin_ang, hsβ, inner_J_comm_abs] at h1
    have h2 := abs_inner_J_triangle (P i).norm_n (P j).norm_n (P k).n (P k).norm_n
    constructor <;> linarith
end Annulus
