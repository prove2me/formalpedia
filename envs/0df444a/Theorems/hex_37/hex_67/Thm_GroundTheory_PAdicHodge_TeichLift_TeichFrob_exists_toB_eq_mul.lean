-- Prove2me | Theorems.hex_37.hex_67.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_toB_eq_mul
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_toB_eq_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:49:11.777403+00:00
-- url     : https://prove2.me/theorems/376713c9-e031-5c96-b331-3dd1ba697d2f
-- title:
--   Teich Frob: exists to B eq mul
-- statement:
--   The Teich Frob construction uses the exists to B eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L297-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L297-L319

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_toB_eq_mul [IsAlgClosed L] (ha : 0 < F.a) {b : T.B} (hb : b ∈ T.Edag)
    (hb0 : b ≠ 0) : ∃ y ∈ T.Edag, y ≠ 0 ∧ ∃ m N : ℕ,
      algebraMap Γ T.B T.π ^ m * F.toB y = algebraMap Γ T.B T.π ^ N * b * y := by sorry
