-- Prove2me | solution 1 for circCoeff_mul_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:36:11.760311+00:00
-- url     : https://prove2.me/submissions/7f317344-3c8d-4935-a165-fc0e043afba8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8b.hex_04.Thm_circCoeff_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (j m : ℤ) (g : CircFun) :
    circCoeff j (g * fourier m) = circCoeff (j - m) g := by
  rw [circCoeff_apply, circCoeff_apply, fourierCoeff, fourierCoeff]
  congr 1
  funext t
  simp only [ContinuousMap.mul_apply, smul_eq_mul]
  rw [show -(j - m) = -j + m by ring, fourier_add]
  ring
