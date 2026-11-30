-- Prove2me | solution 1 for posTrace_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:10:49.886133+00:00
-- url     : https://prove2.me/submissions/9ce9288f-fa3f-4092-88b2-c0d590c1ef59

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_2f.hex_d7.Thm_diagSum_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (c : ℝ) (hc : 0 ≤ c) (A : E →L[ℂ] E) :
    posTrace ((c : ℂ) • A) = ENNReal.ofReal c * posTrace A := by
  simp only [posTrace, diagSum_smul c hc, ENNReal.mul_iSup]
