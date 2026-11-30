-- Prove2me | Theorems.hex_30.hex_57.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_of_mem_Gcon_34a10f2666bd
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_of_mem_Gcon_34a10f2666bd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:19:47.864619+00:00
-- url     : https://prove2.me/theorems/30570db1-1fea-5f0f-bbcf-5ca2448b097c
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists   eq mul of mem Gcon 34a10f2666bd: P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists   eq mul of mem Gcon 34a10f2666bd
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists   eq mul of mem Gcon 34a10f2666bd construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists   eq mul of mem Gcon 34a10f2666bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L253-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L253-L262

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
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
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
variable {F}
variable (F)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_of_mem_Gcon_34a10f2666bd [IsAlgClosed L] (ha : 0 < F.a) {w : Γ} (hw : w ∈ T.Gcon)
    (hw0 : T.red w ≠ 0) : ∃ y ∈ T.Gcon, T.red y ≠ 0 ∧ F.φ y = w * y := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichFrob».«exists_φ_eq_mul_of_mem_Gcon» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_of_mem_Gcon_34a10f2666bd
