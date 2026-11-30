-- Prove2me | Theorems.hex_17.hex_bb.Thm_GroundTheory_PAdicHodge_exists_root_of_isAlgClosed
-- name    : GroundTheory.PAdicHodge.exists_root_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:09.188807+00:00
-- url     : https://prove2.me/theorems/17bbcf1f-a636-427c-9a0a-abfccf118c02
-- title:
--   PAdic Hodge: exists root of is Alg Closed
-- statement:
--   The PAdic Hodge construction uses the exists root of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L39-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L39-L67

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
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
open Polynomial Laurent Filter Topology
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]

theorem GroundTheory.PAdicHodge.exists_root_of_isAlgClosed [IsAlgClosed L] {q : ℕ} (hq : 2 ≤ q) {c : L} (hc : c ≠ 0)
    (b e : L) : ∃ t : L, c * t ^ q - b * t + e = 0 ∧ (e = 0 → b ≠ 0 → t ≠ 0) := by sorry
