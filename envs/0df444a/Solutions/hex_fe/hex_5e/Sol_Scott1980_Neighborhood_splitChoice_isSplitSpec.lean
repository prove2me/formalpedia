-- Prove2me | solution 1 for Scott1980.Neighborhood.splitChoice_isSplitSpec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:23:43.674141+00:00
-- url     : https://prove2.me/submissions/7c77b47e-6527-48ff-a24c-dd1e605b1483

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution : SplitSpec (α := α) splitChoice := by
  intro A B hAB hBU Xn
  classical
  unfold splitChoice
  rw [dif_pos ⟨hAB, hBU⟩]
  exact (exists_split hAB hBU Xn).choose_spec.choose_spec
end Scott1980.Neighborhood
