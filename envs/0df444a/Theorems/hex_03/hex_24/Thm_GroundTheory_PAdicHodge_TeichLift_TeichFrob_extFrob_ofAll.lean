-- Prove2me | Theorems.hex_03.hex_24.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extFrob_ofAll
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_ofAll
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:48:41.330649+00:00
-- url     : https://prove2.me/theorems/0324d2ff-d359-40de-a6bf-9e889ba7544f
-- title:
--   Teich Frob: ext Frob of All
-- statement:
--   The Teich Frob construction uses the ext Frob of All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L91-L94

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_ofAll (F : T.TeichFrob) {b : T.B} (hb : T.ConvAll b)
    (σ : Set.Ioo (0 : ℝ) 1) :
    F.extFrob σ (T.ofAll b hb σ) = T.ofAll (F.toB b) (F.convAll_toB hb) (F.powRadius σ) := by sorry
