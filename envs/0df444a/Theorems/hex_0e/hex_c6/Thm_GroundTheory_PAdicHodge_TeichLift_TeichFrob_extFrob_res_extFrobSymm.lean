-- Prove2me | Theorems.hex_0e.hex_c6.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extFrob_res_extFrobSymm
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_res_extFrobSymm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:53:06.661549+00:00
-- url     : https://prove2.me/theorems/0ec6caff-a80a-55ca-a518-241e142dac6c
-- title:
--   Teich Frob: ext Frob res ext Frob Symm
-- statement:
--   The Teich Frob construction uses the ext Frob res ext Frob Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L409-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L409-L420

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_res_extFrobSymm {τ σ : Set.Ioo (0 : ℝ) 1} (h : (σ : ℝ) ≤ F.rootRadius τ)
    (h' : ((F.powRadius σ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ τ) (x : T.RobbaExt τ) :
    F.extFrob σ (T.res h (F.extFrobSymm τ x)) = T.res h' x := by sorry
