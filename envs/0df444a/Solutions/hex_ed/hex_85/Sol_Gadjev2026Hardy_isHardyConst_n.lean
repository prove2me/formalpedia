-- Prove2me | solution 1 for Gadjev2026Hardy.isHardyConst_n
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:26:02.434074+00:00
-- url     : https://prove2.me/submissions/925cdeb6-36f3-417e-9b61-bf31293e189e

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib
open Gadjev2026Hardy

open Finset Real Filter

theorem solution {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : IsHardyConst p n n := by
  intro a ha
  unfold hardyLHS powSum
  have hP : 0 ≤ ∑ k ∈ Finset.Icc 1 n, a k ^ p := Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (ha k) _)
  have key : ∀ k ∈ Finset.Icc 1 n, ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, a j) ^ p ≤ ∑ k ∈ Finset.Icc 1 n, a k ^ p := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.Icc 1 k) (fun _ => 1 / (k:ℝ)) a
      (fun _ _ => by positivity) (by simp; field_simp) (fun j _ => ha j) hp
    rw [Finset.mul_sum]
    refine hJ.trans ?_
    rw [← Finset.mul_sum]
    have hsub : ∑ j ∈ Finset.Icc 1 k, a j ^ p ≤ ∑ j ∈ Finset.Icc 1 n, a j ^ p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hkn)
        (fun j _ _ => Real.rpow_nonneg (ha j) _)
    have hs0 : 0 ≤ ∑ j ∈ Finset.Icc 1 k, a j ^ p := Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (ha j) _)
    have h1k : 1 / (k:ℝ) ≤ 1 := by rw [div_le_one hk0]; exact_mod_cast hk1
    nlinarith
  calc ∑ k ∈ Finset.Icc 1 n, ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, a j) ^ p
      ≤ ∑ k ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, a k ^ p := Finset.sum_le_sum key
    _ = (n:ℝ) * ∑ k ∈ Finset.Icc 1 n, a k ^ p := by simp


