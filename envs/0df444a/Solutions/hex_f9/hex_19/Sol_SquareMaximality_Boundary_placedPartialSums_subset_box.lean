-- Prove2me | solution 1 for SquareMaximality.Boundary.placedPartialSums_subset_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:41:55.748778+00:00
-- url     : https://prove2.me/submissions/6e57b7a4-2264-44b3-9f24-f92c5fe454c0

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Theorems.hex_8d.hex_09.Thm_SquareMaximality_Boundary_normalizedPartialSums_subset_box
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution
    {n : ℕ} (ω : Word n) (x y : ℕ) :
    placedPartialSums ω x y ⊆ rectangleWindow x y (spanX ω) (spanY ω) := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
  have hbox := mem_rectangleWindow.mp (normalizedPartialSums_subset_box ω hw)
  exact mem_rectangleWindow.mpr ⟨by omega, by omega, by omega, by omega⟩
end SquareMaximality.Boundary
