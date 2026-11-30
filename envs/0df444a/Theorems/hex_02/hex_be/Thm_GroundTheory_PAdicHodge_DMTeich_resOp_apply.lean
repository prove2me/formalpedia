-- Prove2me | Theorems.hex_02.hex_be.Thm_GroundTheory_PAdicHodge_DMTeich_resOp_apply
-- name    : GroundTheory.PAdicHodge.DMTeich.resOp_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:14:11.216809+00:00
-- url     : https://prove2.me/theorems/02be72de-ea6a-5eb9-b750-14cc93f16920
-- title:
--   DMTeich: res Op apply
-- statement:
--   The DMTeich construction uses the res Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L528-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L528-L529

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
variable {ι : Type*}
variable [Fintype ι]
variable {e : ℕ}

theorem GroundTheory.PAdicHodge.DMTeich.resOp_apply (A : Matrix ι ι Γ) (x : ι → L) :
    resOp T A e x = A.map T.red *ᵥ (fun i => x i ^ p ^ e) := by sorry
