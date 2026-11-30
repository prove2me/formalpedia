-- Prove2me | Theorems.hex_33.hex_70.Thm_GroundTheory_PAdicHodge_DMTeich_res_ne_zero_iff
-- name    : GroundTheory.PAdicHodge.DMTeich.res_ne_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:49:20.944567+00:00
-- url     : https://prove2.me/theorems/3370fef2-263f-5a5f-8185-1215734b929e
-- title:
--   DMTeich: res ne zero iff
-- statement:
--   The DMTeich construction uses the res ne zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L424-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L424-L428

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

theorem GroundTheory.PAdicHodge.DMTeich.res_ne_zero_iff {a : T.B} (ha : IsInt U 0 a) (ha0 : a ≠ 0) :
    res U a ≠ 0 ↔ ord U a = 0 := by sorry
