-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.mem_botElem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:20.777433+00:00
-- url     : https://prove2.me/submissions/24a31524-fd25-4acd-8b65-7705eefdacd5

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice
import Definitions.hex_8e.hex_e6.Def_Scott1976_DataTypesAsLattices_Pomega
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution (n : ℕ) : n ∈ botElem ↔ False := by 
  exact Iff.rfl
