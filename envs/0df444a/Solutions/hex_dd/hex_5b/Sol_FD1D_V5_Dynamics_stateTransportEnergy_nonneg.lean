-- Prove2me | solution 1 for FD1D.V5.Dynamics.stateTransportEnergy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:57:58.42357+00:00
-- url     : https://prove2.me/submissions/4eeb2143-55e3-4b43-be3f-adde120b4f46

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Theorems.hex_cd.hex_0d.Thm_FD1D_nodeMass_nonneg


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (x : InventoryState (DyadicNode L) m) :
    0 ≤ stateTransportEnergy a x := by
  unfold stateTransportEnergy TreePolicy.transportEnergy
    internalWeightedSum weightedLevel
  apply Finset.sum_nonneg
  intro d hd
  apply Finset.sum_nonneg
  intro v hv
  exact mul_nonneg (nodeMass_nonneg d v) (sq_nonneg _)
end FD1D.V5.Dynamics
