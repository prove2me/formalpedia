-- Prove2me | solution 1 for SquareMaximality.Boundary.sum_card_rows
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:14.95066+00:00
-- url     : https://prove2.me/submissions/f330b4e1-1d31-40a9-afee-f3c2fc94d7be

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window


attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
section
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open Windows
private theorem card_vacancyByRows (R S : ℕ) (V : Finset LatticePoint)
    (hV : V ⊆ grid R S) :
    (vacancyByRows R S V).card = V.card := by
  classical
  symm
  apply Finset.card_bij (fun z _ => ⟨z.2, z.1⟩)
  · intro z hz
    have hgrid := mem_grid.mp (hV hz)
    simp only [vacancyByRows, Finset.mem_sigma]
    exact ⟨by simpa using hgrid.2, mem_row.mpr ⟨hgrid.1, hz⟩⟩
  · rintro z₁ hz₁ z₂ hz₂ h
    have hy : z₁.2 = z₂.2 := congrArg Sigma.fst h
    have hx : z₁.1 = z₂.1 := congrArg (fun z => z.2) h
    exact Prod.ext hx hy
  · rintro ⟨y, x⟩ h
    simp only [vacancyByRows, Finset.mem_sigma] at h
    exact ⟨(x, y), (mem_row.mp h.2).2, rfl⟩
end Boundary
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (V : Finset LatticePoint) (hV : V ⊆ grid R S) :
    (∑ y ∈ line S, (row R V y).card) = V.card := by
  simpa [vacancyByRows] using card_vacancyByRows R S V hV
end SquareMaximality.Boundary
