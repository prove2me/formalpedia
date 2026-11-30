-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateHazardEnergy_mono_to_depth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:59:03.892175+00:00
-- url     : https://prove2.me/submissions/d0de1ff4-36f6-4eb1-aa72-f10b2a26f200

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_0e.hex_96.Thm_FD1D_HierarchicalDynamics_stateHazardEnergy_step

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m)
    {i j : ℕ} (hij : i ≤ j) (hjL : j ≤ L) :
    stateHazardEnergy a x i ≤ stateHazardEnergy a x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
      exact (ih (by omega)).trans
        (stateHazardEnergy_step a ha x (by omega))
end FD1D.HierarchicalDynamics
