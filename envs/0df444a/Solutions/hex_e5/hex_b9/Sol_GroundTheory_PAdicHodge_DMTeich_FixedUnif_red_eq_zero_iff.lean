-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.FixedUnif.red_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:24:03.841956+00:00
-- url     : https://prove2.me/submissions/18ca79b7-1504-4433-b180-ea9cf5022132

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
open GroundTheory.PAdicHodge.DMTeich.FixedUnif
variable {F : T.TeichFrob} (U : FixedUnif F)
namespace GroundTheory.PAdicHodge.DMTeich.FixedUnif
theorem _root_.solution {x : Γ} : T.red x = 0 ↔ ∃ y, x = U.ϖ0 * y := by
  rw [T.red_eq_zero_iff]
  obtain ⟨w, hw⟩ := U.isUnit_alt₂.exists_right_inv
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨w * y, by rw [ϖ0]; linear_combination (-(T.π * y)) * hw⟩
  · rintro ⟨y, rfl⟩
    exact ⟨U.z * y, by rw [ϖ0]; ring⟩
end GroundTheory.PAdicHodge.DMTeich.FixedUnif
