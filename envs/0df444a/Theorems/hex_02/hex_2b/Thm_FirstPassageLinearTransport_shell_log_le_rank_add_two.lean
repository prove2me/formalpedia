-- Prove2me | Theorems.hex_02.hex_2b.Thm_FirstPassageLinearTransport_shell_log_le_rank_add_two
-- name    : FirstPassageLinearTransport.shell_log_le_rank_add_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:55:54.525302+00:00
-- url     : https://prove2.me/theorems/022b1baa-7e31-43b2-8038-c8f1e49ef07e
-- title:
--   First Passage Linear Transport: shell log le rank add two
-- statement:
--   The First Passage Linear Transport construction uses the shell log le rank add two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/FixedJointExceptionalOrder.lean#L33-L50
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/FixedJointExceptionalOrder.lean#L33-L50

import Definitions.hex_f0.hex_d9.Def_FirstPassageLinearTransport_SharpJointExceptionalOrders
import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences
import Definitions.hex_d3.hex_59.Def_FirstPassageLinearTransport_FixedJointExceptionalOrder
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section

theorem FirstPassageLinearTransport.shell_log_le_rank_add_two
    {M n : ℕ} (hn : n ∈ dyadicShell M) :
    Real.log n ≤ (M : ℝ) + 2 := by sorry
