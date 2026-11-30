-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.kernel_move_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:02:02.772814+00:00
-- url     : https://prove2.me/submissions/91e5d8bd-356c-46be-8cbd-e9ee4c43bcfd

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_ca.hex_93.Thm_FD1D_DeletionRule_kernel_move_pos


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {deleted arrived : DyadicNode L} (hdeleted : 0 < x.1 deleted) :
    0 < kernel a ha hm x
      (InventoryState.move x deleted arrived) :=
  (deletionRule a ha hm).kernel_move_pos x hdeleted
end FD1D.HierarchicalDynamics
