-- Prove2me | solution 2 for ColomboGeneralK2.finRotate_symm_zero_eq_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:15.456787+00:00
-- url     : https://prove2.me/submissions/82cd67ac-2c2d-433a-8851-a2ce34659bc8

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2
theorem solution (n : Nat) :
    (finRotate (n + 1)).symm 0 = Fin.last n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
