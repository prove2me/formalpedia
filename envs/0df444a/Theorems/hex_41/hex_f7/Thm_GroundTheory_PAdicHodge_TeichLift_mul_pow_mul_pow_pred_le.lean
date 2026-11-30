-- Prove2me | Theorems.hex_41.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_mul_pow_mul_pow_pred_le
-- name    : GroundTheory.PAdicHodge.TeichLift.mul_pow_mul_pow_pred_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:48:47.895207+00:00
-- url     : https://prove2.me/theorems/41f7514a-4784-560e-a8f1-ac35d2d6446d
-- title:
--   Teich Lift: mul pow mul pow pred le
-- statement:
--   The Teich Lift construction uses the mul pow mul pow pred le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L175-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L175-L182

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}

theorem GroundTheory.PAdicHodge.TeichLift.mul_pow_mul_pow_pred_le {c S θ : ℝ} {q : ℕ} (hq : 1 ≤ q) (hθ : 0 ≤ θ) (hθc : θ ≤ c)
    (hS : 0 ≤ S) : c * S ^ q * θ ^ (q - 1) ≤ (c * S) ^ q := by sorry
