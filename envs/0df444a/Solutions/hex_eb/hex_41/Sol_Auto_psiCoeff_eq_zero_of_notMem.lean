-- Prove2me | solution 1 for Auto.psiCoeff_eq_zero_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:38:10.362382+00:00
-- url     : https://prove2.me/submissions/4b27af38-d088-4664-9438-2233e823281f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
namespace Auto
theorem _root_.solution (s : ℕ) {n : ℤ}
    (hn : n ∉ Set.Icc (⌊(2 : ℝ) ^ s / 2⌋) (⌈(2 : ℝ) ^ s * 2⌉)) :
    psi (((2:ℝ)⁻¹) ^ s * n) = 0 := by
  have hpow : (0:ℝ) < (2:ℝ) ^ s := by positivity
  have hne : ((2:ℝ) ^ s) ≠ 0 := ne_of_gt hpow
  by_contra hc
  obtain ⟨h1, h2⟩ := support_psi_subset hc
  rw [inv_pow] at h1 h2
  refine hn (Set.mem_Icc.mpr ⟨?_, ?_⟩)
  · have hm := mul_le_mul_of_nonneg_left h1 hpow.le
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hm
    have hle : ((2:ℝ) ^ s / 2) ≤ ((n : ℤ) : ℝ) := by linarith
    calc ⌊(2:ℝ) ^ s / 2⌋ ≤ ⌊((n : ℤ) : ℝ)⌋ := Int.floor_le_floor hle
      _ = n := Int.floor_intCast n
  · have hm := mul_le_mul_of_nonneg_left h2 hpow.le
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hm
    have hle : ((n : ℤ) : ℝ) ≤ (2:ℝ) ^ s * 2 := by linarith
    calc n = ⌈((n : ℤ) : ℝ)⌉ := (Int.ceil_intCast n).symm
      _ ≤ ⌈(2:ℝ) ^ s * 2⌉ := Int.ceil_le_ceil hle
end Auto
