-- Prove2me | Theorems.hex_26.hex_0e.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_mul_sub_lt
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_mul_sub_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:36:57.814923+00:00
-- url     : https://prove2.me/theorems/260e7166-44b3-57da-85ed-95d604d95ca7
-- title:
--   Teich Lift: ext Norm mul sub lt
-- statement:
--   The Teich Lift construction uses the ext Norm mul sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L488-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L488-L500

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_mul_sub_lt {x y : T.RobbaExt ρ0} {c e : T.RobbaExt ρ0} {σ : Set.Ioc (0 : ℝ) ρ0}
    (hc : T.extNorm ρ0 σ (x - c) < T.extNorm ρ0 σ x)
    (he : T.extNorm ρ0 σ (y - e) < T.extNorm ρ0 σ y) :
    T.extNorm ρ0 σ (x * y - c * e) < T.extNorm ρ0 σ (x * y) := by sorry
