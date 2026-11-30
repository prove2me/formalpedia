-- Prove2me | Theorems.hex_2d.hex_5d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___mul_of_ptE_eq_zero_9b3752d4741b
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___mul_of_ptE_eq_zero_9b3752d4741b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:18:55.369579+00:00
-- url     : https://prove2.me/theorems/2d5d8c52-f1b8-4743-9e45-e7304cb97b02
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift exists eq   mul of pt E eq zero 9b3752d4741b: P2 M Ground Theory PAdic Hodge Teich Lift exists eq   mul of pt E eq zero 9b3752d4741b
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift exists eq   mul of pt E eq zero 9b3752d4741b construction uses the P2 M Ground Theory PAdic Hodge Teich Lift exists eq   mul of pt E eq zero 9b3752d4741b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L41-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L41-L58

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___mul_of_ptE_eq_zero_9b3752d4741b {W : Γ} (hW : T.IsBddElt W) (h0 : T.ptE hξ W = 0) :
    ∃ Y : Γ, T.IsBddElt Y ∧ W = ξ * Y := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«exists_eq_ξ_mul_of_ptE_eq_zero» := P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___mul_of_ptE_eq_zero_9b3752d4741b
