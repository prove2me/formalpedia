-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.consistent_iff_interUpTo_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:46:09.600772+00:00
-- url     : https://prove2.me/submissions/b1ce61fa-027e-4463-9bc0-eecc4be34d7b

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Theorems.hex_c5.hex_76.Thm_Scott1980_Neighborhood_NeighborhoodSystem_interUpTo_mem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (X : ℕ → Set α) {n : ℕ}
    (hX : ∀ i, i < n → V.mem (X i)) :
    V.Consistent X n ↔ V.mem (V.interUpTo X n) := by
  constructor
  · exact V.interUpTo_mem X hX
  · intro h; exact ⟨V.interUpTo X n, h, Set.Subset.refl _⟩
end Scott1980.Neighborhood.NeighborhoodSystem
