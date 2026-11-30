-- Prove2me | solution 1 for FD1D.V5.Dynamics.stateRemainder_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:07:57.638778+00:00
-- url     : https://prove2.me/submissions/b9751172-fb45-4fe1-85f2-f7726643aa2d

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_e7.hex_7b.Thm_FD1D_V5_Dynamics_deletionLabel_le_one
import Theorems.hex_91.hex_5f.Thm_FD1D_HierarchicalDynamics_deletionLabel_le_one
import Theorems.hex_cd.hex_0d.Thm_FD1D_nodeMass_nonneg


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ stateRemainder a x := by
  unfold stateRemainder potentialRemainder
  apply Finset.sum_nonneg
  intro d hd
  have hdL : d < L := Finset.mem_range.mp hd
  apply Finset.sum_nonneg
  intro v hv
  have hq := deletionLabel_le_one a ha hm x
    (show d + 1 ≤ L by omega) v
  have hp := nodeMass_nonneg (d + 1) v
  positivity
end FD1D.V5.Dynamics
