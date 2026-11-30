-- Prove2me | Theorems.hex_03.hex_86.Thm_FD1D_HierarchicalDynamics_sum_stateHazardEnergy_le_depth_mul
-- name    : FD1D.HierarchicalDynamics.sum_stateHazardEnergy_le_depth_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:48:23.059882+00:00
-- url     : https://prove2.me/theorems/03868107-fd14-4e43-b872-d45c6aca4895
-- title:
--   Hierarchical Dynamics: sum state Hazard Energy le depth mul
-- statement:
--   The Hierarchical Dynamics construction uses the sum state Hazard Energy le depth mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L900-L913
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L900-L913

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.sum_stateHazardEnergy_le_depth_mul
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    (∑ d ∈ Finset.range L, stateHazardEnergy a x (d + 1)) ≤
      (L : ℝ) * stateHazardEnergy a x L := by sorry
