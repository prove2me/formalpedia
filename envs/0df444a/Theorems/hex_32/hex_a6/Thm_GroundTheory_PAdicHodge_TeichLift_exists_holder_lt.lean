-- Prove2me | Theorems.hex_32.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_exists_holder_lt
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_holder_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:14:50.452742+00:00
-- url     : https://prove2.me/theorems/32a6f924-86c6-4d85-80b9-3cde63660cef
-- title:
--   Teich Lift: exists holder lt
-- statement:
--   The Teich Lift construction uses the exists holder lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean#L91-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean#L91-L103

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.exists_holder_lt {B t ε : ℝ} (hB : 0 < B) (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ B ∧ ∀ δ', 0 ≤ δ' → δ' ≤ δ → B ^ (1 - t) * δ' ^ t < ε := by sorry
