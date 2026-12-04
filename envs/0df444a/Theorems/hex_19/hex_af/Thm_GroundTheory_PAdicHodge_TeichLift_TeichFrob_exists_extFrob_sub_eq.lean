-- Prove2me | Theorems.hex_19.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_extFrob_sub_eq
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_extFrob_sub_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:50:27.452295+00:00
-- url     : https://prove2.me/theorems/19aff531-279f-5ab8-a752-af5e7568a2f6
-- title:
--   Teich Frob: exists ext Frob sub eq
-- statement:
--   The Teich Frob construction uses the exists ext Frob sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L319-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L319-L467

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_extFrob_sub_eq [IsAlgClosed L] (ha : 0 < F.a) (c : ℕ) (ρ0 : Set.Ioo (0 : ℝ) 1)
    (y : T.RobbaExt (F.powRadius ρ0)) :
    ∃ x : T.RobbaExt ρ0, F.extFrob ρ0 x -
      T.πExt (F.powRadius ρ0) ^ c * T.res (F.powRadius_le_self ρ0) x = y := by sorry
