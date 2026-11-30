-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.matOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:47:28.278354+00:00
-- url     : https://prove2.me/submissions/4c25b6f4-27ca-47aa-be7d-4949d1337fe7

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
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution (A : Matrix ι ι Γ) (τ : Γ →+* Γ) (x : ι → Γ) :
    matOp A τ x = A *ᵥ (fun i => τ (x i)) := rfl
end GroundTheory.PAdicHodge.DMTeich
