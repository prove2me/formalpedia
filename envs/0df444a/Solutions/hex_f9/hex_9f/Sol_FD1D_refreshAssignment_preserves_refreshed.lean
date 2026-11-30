-- Prove2me | solution 1 for FD1D.refreshAssignment_preserves_refreshed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:22:44.422654+00:00
-- url     : https://prove2.me/submissions/e76c56ef-5e54-4f4c-8c51-430fb26f953b

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Theorems.hex_1e.hex_77.Thm_FD1D_refreshAssignment_apply_of_lt

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
namespace FD1D
theorem _root_.solution {ι : Type*} {m k : ℕ}
    (initial replenishment : Assignment ι m) (j : Fin m)
    (hj : j.val < k) :
    refreshAssignment initial replenishment (k + 1) j =
      refreshAssignment initial replenishment k j := by
  rw [refreshAssignment_apply_of_lt initial replenishment j hj]
  exact refreshAssignment_apply_of_lt initial replenishment j (by omega)
end FD1D
