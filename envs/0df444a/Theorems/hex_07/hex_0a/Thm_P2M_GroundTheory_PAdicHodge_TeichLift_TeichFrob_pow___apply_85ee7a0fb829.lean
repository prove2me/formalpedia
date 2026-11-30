-- Prove2me | Theorems.hex_07.hex_0a.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow___apply_85ee7a0fb829
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow___apply_85ee7a0fb829
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:13.751017+00:00
-- url     : https://prove2.me/theorems/070aab78-021f-5f1e-a8d9-5a5159d88d42
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob pow   apply 85ee7a0fb829: P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob pow   apply 85ee7a0fb829
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob pow   apply 85ee7a0fb829 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob pow   apply 85ee7a0fb829 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichPow.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichPow.lean#L61-L64

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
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
open UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F G : T.TeichFrob)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow___apply_85ee7a0fb829 (d : ℕ) (x : Γ) : (F.pow d).φ x = F.φ^[d] x := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichFrob».«pow_φ_apply» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow___apply_85ee7a0fb829
