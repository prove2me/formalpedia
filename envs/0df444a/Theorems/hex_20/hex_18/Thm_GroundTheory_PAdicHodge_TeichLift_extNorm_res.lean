-- Prove2me | Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:07:00.237435+00:00
-- url     : https://prove2.me/theorems/2018dd6c-a1d0-47eb-9f96-f295f99e0b18
-- title:
--   Teich Lift: ext Norm res
-- statement:
--   The Teich Lift construction uses the ext Norm res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaComplete.lean#L364-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaComplete.lean#L364-L368

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_res (h : (ρ1 : ℝ) ≤ ρ0) (ρ : Set.Ioc (0 : ℝ) ρ1) (x : T.RobbaExt ρ0) :
    T.extNorm ρ1 ρ (T.res h x) = T.extNorm ρ0 ⟨ρ, ρ.2.1, ρ.2.2.trans h⟩ x := by sorry
