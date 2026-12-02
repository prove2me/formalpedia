-- Prove2me | solution 1 for SquareMaximality.Windows.mem_rightBoundaryRun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:08.612948+00:00
-- url     : https://prove2.me/submissions/9590dfc2-a84d-4f7a-9a22-aa3c349cbf7a

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution {L x : ℕ} {B : Finset ℕ} :
    x ∈ rightBoundaryRun L B ↔ x ≤ L ∧ Finset.Icc x L ⊆ B := by
  simp [rightBoundaryRun]
end SquareMaximality.Windows
