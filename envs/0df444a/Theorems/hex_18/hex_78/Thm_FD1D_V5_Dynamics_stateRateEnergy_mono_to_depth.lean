-- Prove2me | Theorems.hex_18.hex_78.Thm_FD1D_V5_Dynamics_stateRateEnergy_mono_to_depth
-- name    : FD1D.V5.Dynamics.stateRateEnergy_mono_to_depth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:41.151652+00:00
-- url     : https://prove2.me/theorems/187801c3-7b47-55c6-bdd1-aa7c9e2582bb
-- title:
--   Dynamics: state Rate Energy mono to depth
-- statement:
--   The Dynamics construction uses the state Rate Energy mono to depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L412-L421
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L412-L421

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.stateRateEnergy_mono_to_depth
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {i j : ℕ} (hij : i ≤ j) (hjL : j ≤ L) :
    stateRateEnergy a x i ≤ stateRateEnergy a x j := by sorry
