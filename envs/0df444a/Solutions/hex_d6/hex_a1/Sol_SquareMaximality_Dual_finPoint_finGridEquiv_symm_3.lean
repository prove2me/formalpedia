-- Prove2me | solution 3 for SquareMaximality.Dual.finPoint_finGridEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:54.934672+00:00
-- url     : https://prove2.me/submissions/44a8023b-083a-48a4-b8c3-feb6f0ab9049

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold finPoint; try unfold finGridEquiv; try unfold symm; first | rfl | omega | ring | norm_num | simp_all | grind)
