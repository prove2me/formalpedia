-- Prove2me | Theorems.hex_34.hex_30.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_d07ba6bb3095
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_d07ba6bb3095
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:16.455233+00:00
-- url     : https://prove2.me/theorems/3430fbdb-8e54-4d1e-bad1-324c26cdc7b6
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists   eq mul d07ba6bb3095: P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists   eq mul d07ba6bb3095
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists   eq mul d07ba6bb3095 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists   eq mul d07ba6bb3095 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L227-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L227-L251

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_d07ba6bb3095 [IsAlgClosed L] (ha : 0 < F.a) {w : Γ} (hw0 : T.red w ≠ 0) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hw : ConvergesAt (T.zcoeff w) ρ) {Y : ℝ} (hY : 0 ≤ Y)
    (hW : gaussNorm (T.zcoeff w) ρ ≤ Y ^ (p ^ F.a - 1)) :
    ∃ y : Γ, T.red y ≠ 0 ∧ F.φ y = w * y ∧ ∀ n : ℕ, ‖T.coeff y n‖ * ρ ^ n ≤ Y := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichFrob».«exists_φ_eq_mul» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_d07ba6bb3095
