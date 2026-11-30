-- Prove2me | solution 1 for posTrace_le_add_traceNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:45.810203+00:00
-- url     : https://prove2.me/submissions/243fe26b-ea2e-4cce-b497-819f997880ed

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_b1.hex_4a.Thm_diagSum_le_add

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (A B : E →L[ℂ] E) :
    posTrace A ≤ posTrace B + traceNorm (A - B) := by
  refine iSup_le fun n => iSup_le fun v => iSup_le fun hv => ?_
  refine (diagSum_le_add A B v).trans (add_le_add ?_ ?_)
  · exact le_iSup_of_le n (le_iSup_of_le v (le_iSup_of_le hv le_rfl))
  · exact le_iSup_of_le n (le_iSup_of_le v (le_iSup_of_le v (le_iSup_of_le hv
      (le_iSup_of_le hv le_rfl))))
