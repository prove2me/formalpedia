-- Prove2me | solution 1 for FD1D.V5.Transport.stationary_expected_haarL2_eq_transportEnergy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:37:21.63005+00:00
-- url     : https://prove2.me/submissions/04ed16ee-b04b-4d60-a79d-60bd82def094

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_f2.hex_51.Thm_FD1D_V5_Transport_expected_haarL2_eq_transportEnergy
import Theorems.hex_2e.hex_b1.Thm_FD1D_V5_TreeSymmetry_stationary_lawInvariant


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ : (Dynamics.kernel a ha hm).IsStationary μ) :
    μ.expect (fun x =>
        haarL2 (haarNodeLeft (L := L)) (haarNodeWidth (L := L))
          (stateHaarCoefficient a x)) =
      (1 / 12) * μ.expect (Dynamics.stateTransportEnergy a) := by
  apply expected_haarL2_eq_transportEnergy a μ
  intro d v
  exact V5.TreeSymmetry.stationary_lawInvariant
    d.isLt v a ha hm hμ
end FD1D.V5.Transport
