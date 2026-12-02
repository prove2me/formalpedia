-- Prove2me | solution 1 for SquareMaximality.Windows.intervalComponent_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:37.289823+00:00
-- url     : https://prove2.me/submissions/6457038a-ed66-4985-be82-1fa93eed43b2

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution {L a x z : ℕ} {B : Finset ℕ}
    (hz : z ∈ intervalComponent L B a) (hax : a ≤ x) (hxz : x ≤ z) :
    x ∈ intervalComponent L B a := by
  rw [mem_intervalComponent] at hz ⊢
  refine ⟨hax, hxz.trans hz.2.1, ?_⟩
  intro y hy
  exact hz.2.2 (by simp only [Finset.mem_Icc] at hy ⊢; omega)
end SquareMaximality.Windows
