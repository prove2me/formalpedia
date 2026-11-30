-- Prove2me | Theorems.hex_2a.hex_9f.Thm_FD1D_HierarchicalDynamics_statePotential_le_log_one_add
-- name    : FD1D.HierarchicalDynamics.statePotential_le_log_one_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:23:17.986793+00:00
-- url     : https://prove2.me/theorems/2a9f0eea-b383-450c-8f98-6d66b8cacbed
-- title:
--   Hierarchical Dynamics: state Potential le log one add
-- statement:
--   The Hierarchical Dynamics construction uses the state Potential le log one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L933-L938
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L933-L938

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

theorem FD1D.HierarchicalDynamics.statePotential_le_log_one_add
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    statePotential a x ≤ Real.log (1 + (m : ℝ) / a) := by sorry
