-- Prove2me | solution 2 for SquareMaximality.Dual.finPoint_finGridEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:15:14.895894+00:00
-- url     : https://prove2.me/submissions/dacc96de-71eb-4222-a007-50c959c20fef

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
theorem solution
    (R S : ℕ) (z : {z // z ∈ Boundary.grid R S}) :
    finPoint ((finGridEquiv R S).symm z) = z.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
