-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.intervalMass_le_count_add_a_mul_hazard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:51:29.61765+00:00
-- url     : https://prove2.me/submissions/c03c56e4-0b95-4535-aa8d-cc9cb33ad5d5

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_4a.hex_03.Thm_FD1D_HierarchicalPolicy_intervalMass_le_regularized_count_mul_hazard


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
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    nodeMass d v ≤
      ((countLabel x d v : ℝ) + a) * hazardLabel a x d v :=
  HierarchicalPolicy.intervalMass_le_regularized_count_mul_hazard
    (aggregatedInventory x) ha hm hdL v
end FD1D.HierarchicalDynamics
