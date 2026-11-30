-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.ord_eq_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:40.40013+00:00
-- url     : https://prove2.me/submissions/2fdeb2f1-69a5-4ce6-a6c4-323bb6a80e75

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_bd.hex_00.Thm_GroundTheory_PAdicHodge_DMTeich_ord_eq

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
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution {a : T.B} {n : ℤ} {w : Γ} (hw : T.red w ≠ 0)
    (h : a = U.ϖ ^ n * algebraMap Γ T.B w) : ord U a = n := by
  obtain ⟨u, rfl⟩ := isUnit_of_red_ne_zero T hw
  exact ord_eq h
end GroundTheory.PAdicHodge.DMTeich
