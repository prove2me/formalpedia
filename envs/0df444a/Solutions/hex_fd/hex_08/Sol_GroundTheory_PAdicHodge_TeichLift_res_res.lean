-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.res_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:31:54.155563+00:00
-- url     : https://prove2.me/submissions/11e8d45c-399d-412b-a7e7-3999478d8f0e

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
theorem _root_.solution {ρ2 : Set.Ioo (0 : ℝ) 1} (h12 : (ρ1 : ℝ) ≤ ρ0) (h23 : (ρ2 : ℝ) ≤ ρ1)
    (x : T.RobbaExt ρ0) : T.res h23 (T.res h12 x) = T.res (h23.trans h12) x :=
  Completion.induction_on x
    (isClosed_eq ((T.continuous_res _).comp (T.continuous_res _)) (T.continuous_res _))
    fun b => by rw [res_coe, res_coe, res_coe]; rfl
end GroundTheory.PAdicHodge.TeichLift
