-- Prove2me | Theorems.hex_24.hex_72.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_digLe_9952857a1fef
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_digLe_9952857a1fef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:28:14.963334+00:00
-- url     : https://prove2.me/theorems/247293b0-2e1d-5946-bdb1-6591441b1963
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift exists eq   pow mul dig Le 9952857a1fef: P2 M Ground Theory PAdic Hodge Teich Lift exists eq   pow mul dig Le 9952857a1fef
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift exists eq   pow mul dig Le 9952857a1fef construction uses the P2 M Ground Theory PAdic Hodge Teich Lift exists eq   pow mul dig Le 9952857a1fef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedBridge.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedBridge.lean#L79-L84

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_digLe_9952857a1fef {x : Γ} {M : ℕ} (hx : x ∈ Ideal.span {T.π ^ M}) {Θ : ℝ}
    (hd : T.DigLe x Θ) : ∃ x', x = T.π ^ M * x' ∧ T.DigLe x' Θ := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«exists_eq_π_pow_mul_digLe» := P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_digLe_9952857a1fef
