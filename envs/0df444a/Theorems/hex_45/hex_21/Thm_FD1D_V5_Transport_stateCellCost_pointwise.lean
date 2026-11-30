-- Prove2me | Theorems.hex_45.hex_21.Thm_FD1D_V5_Transport_stateCellCost_pointwise
-- name    : FD1D.V5.Transport.stateCellCost_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:33:59.97482+00:00
-- url     : https://prove2.me/theorems/452132bc-6850-537e-80a2-b106f5be420c
-- title:
--   Transport: state Cell Cost pointwise
-- statement:
--   The Transport construction uses the state Cell Cost pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L545-L571
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L545-L571

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_a1.hex_7d.Thm_FD1D_HierarchicalDynamics_stateCellCost_pointwise

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.stateCellCost_pointwise
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateCellCost a ha hm x ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        cdfTransportArea
          (haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L))
            (stateHaarCoefficient a x)) := by sorry
