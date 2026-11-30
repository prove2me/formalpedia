-- Prove2me | Theorems.hex_27.hex_51.Thm_GroundTheory_PAdicHodge_DMTeich_ofCoord_eq_zero
-- name    : GroundTheory.PAdicHodge.DMTeich.ofCoord_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:19:11.715807+00:00
-- url     : https://prove2.me/theorems/2751cbc0-3fb2-5099-8828-1fd659a73c07
-- title:
--   DMTeich: of Coord eq zero
-- statement:
--   The DMTeich construction uses the of Coord eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L643-L647
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L643-L647

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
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
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {H : Type*} [AddCommGroup H] [Module T.B H]

theorem GroundTheory.PAdicHodge.DMTeich.ofCoord_eq_zero {n : ℕ} {b : Fin n → H} (hb : LinearIndependent T.B b)
    {x : Fin n → Γ} (h : ofCoord T b x = 0) : x = 0 := by sorry
