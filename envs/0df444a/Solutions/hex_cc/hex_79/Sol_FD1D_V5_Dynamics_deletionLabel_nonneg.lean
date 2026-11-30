-- Prove2me | solution 1 for FD1D.V5.Dynamics.deletionLabel_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:56:45.830098+00:00
-- url     : https://prove2.me/submissions/384621f4-d0a0-424a-930e-ad3b176cd299

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_aa.hex_89.Thm_FD1D_HierarchicalPolicy_deletionMass_nonneg
import Theorems.hex_ee.hex_de.Thm_FD1D_V5_TreePolicy_deletionMass_nonneg


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    0 ≤ deletionLabel a x d v :=
  TreePolicy.deletionMass_nonneg
    (aggregatedInventory x) ha hm hdL v
end FD1D.V5.Dynamics
