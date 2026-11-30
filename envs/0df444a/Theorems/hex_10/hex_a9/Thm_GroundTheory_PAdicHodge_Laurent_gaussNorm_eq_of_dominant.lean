-- Prove2me | Theorems.hex_10.hex_a9.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_eq_of_dominant
-- name    : GroundTheory.PAdicHodge.Laurent.gaussNorm_eq_of_dominant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:31:05.262789+00:00
-- url     : https://prove2.me/theorems/10a939f6-825c-4d63-acd0-e71a0fa18dd7
-- title:
--   Laurent: gauss Norm eq of dominant
-- statement:
--   The Laurent construction uses the gauss Norm eq of dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L404-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L404-L406

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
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
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.gaussNorm_eq_of_dominant (hs : ∀ n, n < L ∨ H < n → P n = 0) {N : ℤ}
    (hdom : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P N‖ * τ ^ N) : gaussNorm P τ = ‖P N‖ * τ ^ N := by sorry
