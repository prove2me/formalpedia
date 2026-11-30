-- Prove2me | Theorems.hex_1e.hex_79.Thm_GroundTheory_PAdicHodge_TeichLift_zcoeff_weight_le
-- name    : GroundTheory.PAdicHodge.TeichLift.zcoeff_weight_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:11:53.443862+00:00
-- url     : https://prove2.me/theorems/1e798448-0052-4981-996e-b7ac51f6d2ef
-- title:
--   Teich Lift: zcoeff weight le
-- statement:
--   The Teich Lift construction uses the zcoeff weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L143-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L143-L148

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.zcoeff_weight_le {x : Γ} {ρ Y : ℝ} (hY : 0 ≤ Y)
    (h : ∀ n : ℕ, ‖T.coeff x n‖ * ρ ^ n ≤ Y) (j : ℤ) : ‖T.zcoeff x j‖ * ρ ^ j ≤ Y := by sorry
