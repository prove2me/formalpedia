-- Prove2me | solution 1 for Auto.continuous_hilbertKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:47:12.641285+00:00
-- url     : https://prove2.me/submissions/b4600600-06e1-425d-be53-fa4057746491

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (N : ℕ) : Continuous (hilbertKernel N) := by
  unfold hilbertKernel
  fun_prop
end Auto
