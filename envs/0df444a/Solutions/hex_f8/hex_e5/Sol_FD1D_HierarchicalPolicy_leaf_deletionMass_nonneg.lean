-- Prove2me | solution 1 for FD1D.HierarchicalPolicy.leaf_deletionMass_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:08:30.758537+00:00
-- url     : https://prove2.me/submissions/a9938776-8d82-4617-bb0f-2d6051df9daa

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Theorems.hex_aa.hex_89.Thm_FD1D_HierarchicalPolicy_deletionMass_nonneg

set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
namespace FD1D.HierarchicalPolicy
theorem _root_.solution (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (hm : 0 < m) (v : DyadicNode L) :
    0 ≤ deletionMass I a L v :=
  deletionMass_nonneg I ha hm le_rfl v
end FD1D.HierarchicalPolicy
