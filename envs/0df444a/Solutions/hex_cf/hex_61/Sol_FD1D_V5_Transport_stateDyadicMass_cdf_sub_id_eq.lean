-- Prove2me | solution 1 for FD1D.V5.Transport.stateDyadicMass_cdf_sub_id_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:46:36.343286+00:00
-- url     : https://prove2.me/submissions/62cd4986-c096-4a5b-a4dd-d50eba59df25

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_79.hex_c0.Thm_FD1D_V5_Transport_stateDyadicMass_haarSeries_eq
import Theorems.hex_ea.hex_72.Thm_FD1D_DyadicMass_quantile_discrepancy_eq_haar
import Theorems.hex_9a.hex_8c.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_haarSeries_eq


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (stateDyadicMass a x).piecewiseCDF z - z =
      haarCombination (haarNodeLeft (L := L))
        (haarNodeWidth (L := L))
        (stateHaarCoefficient a x) z := by
  calc
    (stateDyadicMass a x).piecewiseCDF z - z =
        (stateDyadicMass a x).haarSeries z :=
      (stateDyadicMass a x).quantile_discrepancy_eq_haar
        (stateDyadicMass_isProbability a ha hm x) hz
    _ = _ := stateDyadicMass_haarSeries_eq a x hz
end FD1D.V5.Transport
