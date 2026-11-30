-- Prove2me | solution 1 for FD1D.V5.Dynamics.intervalMass_le_count_add_half_mul_rate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:06:02.232785+00:00
-- url     : https://prove2.me/submissions/c2d349b1-c75a-43b0-b40b-80ebf1e1dd85

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_59.hex_f3.Thm_FD1D_V5_TreePolicy_intervalMass_le_count_add_half_mul_rate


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
    nodeMass d v ≤
      ((countLabel x d v : ℝ) + a / 2) * rateLabel a x d v :=
  TreePolicy.intervalMass_le_count_add_half_mul_rate
    (aggregatedInventory x) ha hm hdL v
end FD1D.V5.Dynamics
