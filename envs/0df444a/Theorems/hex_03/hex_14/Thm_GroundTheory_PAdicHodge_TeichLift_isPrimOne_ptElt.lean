-- Prove2me | Theorems.hex_03.hex_14.Thm_GroundTheory_PAdicHodge_TeichLift_isPrimOne_ptElt
-- name    : GroundTheory.PAdicHodge.TeichLift.isPrimOne_ptElt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:22:20.210077+00:00
-- url     : https://prove2.me/theorems/03142e97-c432-401a-aa9d-666a4f993b43
-- title:
--   Teich Lift: is Prim One pt Elt
-- statement:
--   The Teich Lift construction uses the is Prim One pt Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUntilt.lean#L959-L1002
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUntilt.lean#L959-L1002

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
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
open Laurent Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int}
variable (hξ : T.IsPrimOne ξ)

theorem GroundTheory.PAdicHodge.TeichLift.isPrimOne_ptElt {c : L} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) : T.IsPrimOne (T.ptElt hc1.le) := by sorry
