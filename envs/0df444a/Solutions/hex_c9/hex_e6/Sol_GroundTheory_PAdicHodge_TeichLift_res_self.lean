-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.res_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:03:05.637149+00:00
-- url     : https://prove2.me/submissions/63ea4bba-c4b4-4fe7-a5db-2c54fa7e2293

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Theorems.hex_c6.hex_4b.Thm_GroundTheory_PAdicHodge_TeichLift_res_coe
import Theorems.hex_41.hex_e7.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_res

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.RobbaExt ρ0) : T.res (le_refl (ρ0 : ℝ)) x = x :=
  Completion.induction_on x (isClosed_eq (T.continuous_res _) continuous_id)
    fun b => by rw [res_coe]; rfl
end GroundTheory.PAdicHodge.TeichLift
