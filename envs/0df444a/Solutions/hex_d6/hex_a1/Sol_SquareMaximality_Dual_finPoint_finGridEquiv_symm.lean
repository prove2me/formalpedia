-- Prove2me | solution 1 for SquareMaximality.Dual.finPoint_finGridEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:57.562164+00:00
-- url     : https://prove2.me/submissions/e43e8695-a7f7-448f-82c7-b4dbb0204338

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution
    (R S : ℕ) (z : {z // z ∈ Boundary.grid R S}) :
    finPoint ((finGridEquiv R S).symm z) = z.1 := by
  exact congrArg Subtype.val ((finGridEquiv R S).apply_symm_apply z)
end SquareMaximality.Dual
