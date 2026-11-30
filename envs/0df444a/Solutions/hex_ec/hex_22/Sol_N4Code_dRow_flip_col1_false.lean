-- Prove2me | solution 1 for N4Code.dRow_flip_col1_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:07:47.18067+00:00
-- url     : https://prove2.me/submissions/0021e0ab-309d-493b-8ad0-4bebad934a37

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_97.hex_67.Thm_N4Code_dRow_eq_hammingDist


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (i : Fin 4) (hb : colBit i col1 = false) :
    (y t = true → dRow C i (flipBit t y) = dRow C i y - 1) ∧
      (y t = false → dRow C i (flipBit t y) = dRow C i y + 1) := by
  rw [dRow_eq_hammingDist, dRow_eq_hammingDist]
  have ht0 : (row C i) t = false := by
    unfold row
    rw [hcol]
    exact hb
  constructor
  · intro hyt
    unfold hammingDist hammingWeight
    have hsplit_new := sum_split_at
      (fun u : Fin n => if bitXor (row C i) (flipBit t y) u = true then 1 else 0) t
    have hsplit_old := sum_split_at
      (fun u : Fin n => if bitXor (row C i) y u = true then 1 else 0) t
    have hS : (∑ u ∈ (Finset.univ.erase t),
        if bitXor (row C i) (flipBit t y) u = true then 1 else 0) =
        ∑ u ∈ (Finset.univ.erase t), if bitXor (row C i) y u = true then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      have ht : u ≠ t := (Finset.mem_erase.mp hu).1
      simp [bitXor, flipBit, ht]
    have htnew : (if bitXor (row C i) (flipBit t y) t = true then 1 else 0) = 0 := by
      have : bitXor (row C i) (flipBit t y) t = false := by
        simp [bitXor, flipBit, ht0, hyt]
      simp [this]
    have htold : (if bitXor (row C i) y t = true then 1 else 0) = 1 := by
      have : bitXor (row C i) y t = true := by
        simp [bitXor, ht0, hyt]
      simp [this]
    rw [hsplit_new, hsplit_old, hS, htnew, htold]
    omega
  · intro hyt
    unfold hammingDist hammingWeight
    have hsplit_new := sum_split_at
      (fun u : Fin n => if bitXor (row C i) (flipBit t y) u = true then 1 else 0) t
    have hsplit_old := sum_split_at
      (fun u : Fin n => if bitXor (row C i) y u = true then 1 else 0) t
    have hS : (∑ u ∈ (Finset.univ.erase t),
        if bitXor (row C i) (flipBit t y) u = true then 1 else 0) =
        ∑ u ∈ (Finset.univ.erase t), if bitXor (row C i) y u = true then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      have ht : u ≠ t := (Finset.mem_erase.mp hu).1
      simp [bitXor, flipBit, ht]
    have htnew : (if bitXor (row C i) (flipBit t y) t = true then 1 else 0) = 1 := by
      have : bitXor (row C i) (flipBit t y) t = true := by
        simp [bitXor, flipBit, ht0, hyt]
      simp [this]
    have htold : (if bitXor (row C i) y t = true then 1 else 0) = 0 := by
      have : bitXor (row C i) y t = false := by
        simp [bitXor, ht0, hyt]
      simp [this]
    rw [hsplit_new, hsplit_old, hS, htnew, htold]
end N4Code
