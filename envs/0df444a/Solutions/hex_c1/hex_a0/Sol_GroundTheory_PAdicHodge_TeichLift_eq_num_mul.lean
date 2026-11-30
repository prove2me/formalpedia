-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.eq_num_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:49:37.981054+00:00
-- url     : https://prove2.me/submissions/06815801-9c2d-48d3-885e-711f21d8698f

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Theorems.hex_2d.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_num_spec
import Theorems.hex_d3.hex_f8.Thm_GroundTheory_PAdicHodge_TeichLift_invSelf_pow_mul_pow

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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (b : T.B) :
    b = algebraMap Γ T.B (T.num b) * IsLocalization.Away.invSelf T.π ^ T.den b := by
  rw [← T.num_spec, mul_assoc, mul_comm (_ ^ _), T.invSelf_pow_mul_pow, mul_one]
end GroundTheory.PAdicHodge.TeichLift
