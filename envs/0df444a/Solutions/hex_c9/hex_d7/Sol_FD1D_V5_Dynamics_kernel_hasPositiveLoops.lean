-- Prove2me | solution 1 for FD1D.V5.Dynamics.kernel_hasPositiveLoops
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:00:11.271848+00:00
-- url     : https://prove2.me/submissions/0a98059d-4cbf-4544-ac80-4420ef092b57

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_ea.hex_9a.Thm_FD1D_DeletionRule_kernel_hasPositiveLoops


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (kernel (L := L) a ha hm).HasPositiveLoops :=
  (deletionRule a ha hm).kernel_hasPositiveLoops
end FD1D.V5.Dynamics
