-- Prove2me | solution 1 for Scott1980.Neighborhood.triSys.triple_interUpTo_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:20:34.736053+00:00
-- url     : https://prove2.me/submissions/4c26263b-e7e6-4c54-8a0d-bfcc81506a59

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Theorems.hex_f9.hex_1a.Thm_Scott1980_Neighborhood_triSys_master
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.triSys
namespace Scott1980.Neighborhood.triSys
theorem _root_.solution : triSys.interUpTo triple 3 = (∅ : Set (Fin 3)) := by
  simp only [NeighborhoodSystem.interUpTo_succ, NeighborhoodSystem.interUpTo_zero, triSys_master]
  ext x
  fin_cases x <;> simp [triple, A, B, Cc]
end Scott1980.Neighborhood.triSys
