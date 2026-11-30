-- Prove2me | Theorems.hex_25.hex_fe.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_extFrob
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_extFrob
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:55:30.211397+00:00
-- url     : https://prove2.me/theorems/25fe2416-de2a-5762-9176-5391f87d6c6e
-- title:
--   Teich Frob: ext Norm ext Frob
-- statement:
--   The Teich Frob construction uses the ext Norm ext Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L374-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L374-L382

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_extFrob (σ : Set.Ioo (0 : ℝ) 1) (r : Set.Ioc (0 : ℝ) σ) (x : T.RobbaExt σ) :
    T.extNorm (F.powRadius σ) (F.powRad r) (F.extFrob σ x) = T.extNorm σ r x ^ p ^ F.a := by sorry
