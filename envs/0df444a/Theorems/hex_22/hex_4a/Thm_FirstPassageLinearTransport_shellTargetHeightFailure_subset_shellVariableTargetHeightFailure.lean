-- Prove2me | Theorems.hex_22.hex_4a.Thm_FirstPassageLinearTransport_shellTargetHeightFailure_subset_shellVariableTargetHeightFailure
-- name    : FirstPassageLinearTransport.shellTargetHeightFailure_subset_shellVariableTargetHeightFailure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:55:02.137726+00:00
-- url     : https://prove2.me/theorems/224afb22-fb2a-485a-bc4d-3a9c085a1e02
-- title:
--   First Passage Linear Transport: shell Target Height Failure subset shell Variable Target Height Failure
-- statement:
--   The First Passage Linear Transport construction uses the shell Target Height Failure subset shell Variable Target Height Failure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/SharpJointExceptionalOrders.lean#L39-L55
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/SharpJointExceptionalOrders.lean#L39-L55

import Definitions.hex_09.hex_32.Def_FirstPassageLinearTransport_ReciprocalHeightObstruction
import Definitions.hex_f0.hex_d9.Def_FirstPassageLinearTransport_SharpJointExceptionalOrders
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped BigOperators Real Topology
noncomputable section

theorem FirstPassageLinearTransport.shellTargetHeightFailure_subset_shellVariableTargetHeightFailure
    {M : ℕ} {f u : ℕ → ℝ} {U : ℝ}
    (hu : ∀ n : ℕ, n ∈ dyadicShell M → u n ≤ U) :
    shellTargetHeightFailure M f U ⊆
      shellVariableTargetHeightFailure M f u := by sorry
