-- Prove2me | solution 1 for Auto.hilbertKernelL1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:41:26.32897+00:00
-- url     : https://prove2.me/submissions/29bfe15e-1861-44bb-b4f4-77e2971c7e3a

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (N : ℕ) : 0 ≤ hilbertKernelL1 N := by
  refine intervalIntegral.integral_nonneg (by norm_num) fun θ _ ↦ abs_nonneg _
end Auto
