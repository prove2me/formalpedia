-- Prove2me | Theorems.hex_17.hex_d2.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_exists_bddB_eq___mul_add_6d3e9472df63
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_exists_bddB_eq___mul_add_6d3e9472df63
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:51:49.005059+00:00
-- url     : https://prove2.me/theorems/17d2f074-414e-554c-aaa7-d38e81fb2ef2
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift exists bdd B eq   mul add 6d3e9472df63: P2 M Ground Theory PAdic Hodge Teich Lift exists bdd B eq   mul add 6d3e9472df63
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift exists bdd B eq   mul add 6d3e9472df63 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift exists bdd B eq   mul add 6d3e9472df63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L83-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L83-L113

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_exists_bddB_eq___mul_add_6d3e9472df63 {U : Γ} (hU : T.IsBddElt U) (N : ℕ)
    (hw : ‖T.ptEvalB hξ (T.bddB U N)‖ ≤ 1) :
    ∃ Y : Γ, T.IsBddElt Y ∧ ∃ z : L, ‖z‖ = ‖T.ptEvalB hξ (T.bddB U N)‖ ∧ ∃ V ∈ T.int,
      T.bddB U N = algebraMap Γ T.B ξ * T.bddB Y N + algebraMap Γ T.B (T.teich z * V) := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«exists_bddB_eq_ξ_mul_add» := P2M_GroundTheory_PAdicHodge_TeichLift_exists_bddB_eq___mul_add_6d3e9472df63
