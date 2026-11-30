-- Prove2me | Theorems.hex_43.hex_f8.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_DigLe___pow_mul_8ffccfb557ee
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_DigLe___pow_mul_8ffccfb557ee
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:28:13.512381+00:00
-- url     : https://prove2.me/theorems/43f8a3fe-7f03-5738-b8e7-ca7c26217a36
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Dig Le   pow mul 8ffccfb557ee: P2 M Ground Theory PAdic Hodge Teich Lift Dig Le   pow mul 8ffccfb557ee
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Dig Le   pow mul 8ffccfb557ee construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Dig Le   pow mul 8ffccfb557ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedBridge.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedBridge.lean#L73-L77

import Mathlib
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem P2M_GroundTheory_PAdicHodge_TeichLift_DigLe___pow_mul_8ffccfb557ee {x : Γ} {Θ : ℝ} (hx : T.DigLe x Θ) (hΘ : 0 ≤ Θ) (N : ℕ) :
    T.DigLe (T.π ^ N * x) Θ := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«DigLe».«π_pow_mul» := P2M_GroundTheory_PAdicHodge_TeichLift_DigLe___pow_mul_8ffccfb557ee
