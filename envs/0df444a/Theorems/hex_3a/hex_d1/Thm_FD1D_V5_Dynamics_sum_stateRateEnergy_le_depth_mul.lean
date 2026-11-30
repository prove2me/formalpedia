-- Prove2me | Theorems.hex_3a.hex_d1.Thm_FD1D_V5_Dynamics_sum_stateRateEnergy_le_depth_mul
-- name    : FD1D.V5.Dynamics.sum_stateRateEnergy_le_depth_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:49.971164+00:00
-- url     : https://prove2.me/theorems/3ad16456-f9d1-4829-a70c-44a9a26eb320
-- title:
--   Dynamics: sum state Rate Energy le depth mul
-- statement:
--   The Dynamics construction uses the sum state Rate Energy le depth mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L458-L471
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L458-L471

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.sum_stateRateEnergy_le_depth_mul
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    (∑ d ∈ Finset.range L, stateRateEnergy a x (d + 1)) ≤
      (L : ℝ) * stateRateEnergy a x L := by sorry
