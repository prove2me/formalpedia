-- Prove2me | Theorems.hex_1c.hex_e4.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_pow
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:35:42.522351+00:00
-- url     : https://prove2.me/theorems/1ce44096-3d04-558b-ae08-7b01e1968638
-- title:
--   Teich Lift: ext Norm pow
-- statement:
--   The Teich Lift construction uses the ext Norm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L459-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L459-L463

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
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
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
variable [CompleteSpace L]

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_pow (ρ : Set.Ioc (0 : ℝ) ρ1) (x : T.RobbaExt ρ1) (n : ℕ) :
    T.extNorm ρ1 ρ (x ^ n) = T.extNorm ρ1 ρ x ^ n := by sorry
