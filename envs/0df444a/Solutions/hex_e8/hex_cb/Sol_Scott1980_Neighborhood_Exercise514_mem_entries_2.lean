-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise514.mem_entries
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:33.941131+00:00
-- url     : https://prove2.me/submissions/c26e0adf-dfba-4930-836b-239a4cc4b174

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513
theorem solution {n : ℕ} {ns : List ℕ} : n ∈ entries ns ↔ n ∈ ns := by 
  exact Iff.rfl
