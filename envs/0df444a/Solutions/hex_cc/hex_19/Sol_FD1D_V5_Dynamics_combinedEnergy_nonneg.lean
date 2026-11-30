-- Prove2me | solution 1 for FD1D.V5.Dynamics.combinedEnergy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:30:18.427307+00:00
-- url     : https://prove2.me/submissions/105127a3-8eed-4532-b106-f26c8aaaf816

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Theorems.hex_5b.hex_37.Thm_FD1D_V5_Dynamics_stateRateEnergy_nonneg
import Theorems.hex_dd.hex_5b.Thm_FD1D_V5_Dynamics_stateTransportEnergy_nonneg

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (x : InventoryState (DyadicNode L) m) :
    0 ≤ combinedEnergy a x := by
  unfold combinedEnergy
  exact add_nonneg
    (mul_nonneg (div_nonneg (sq_nonneg a) (by norm_num))
      (stateRateEnergy_nonneg a x L))
    (stateTransportEnergy_nonneg a x)
end FD1D.V5.Dynamics
