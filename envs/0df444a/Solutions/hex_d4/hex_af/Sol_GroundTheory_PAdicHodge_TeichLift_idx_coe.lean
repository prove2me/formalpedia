-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.idx_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:44:18.286259+00:00
-- url     : https://prove2.me/submissions/5079da3d-26da-4229-a466-a0f4a9e8c859

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton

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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {b : T.Econ ρ0} (hb : (b : T.RobbaExt ρ0) ≠ 0) {ρ : ℝ} (h : 0 < ρ ∧ ρ < ρ0) :
    T.lowIdx (b : T.RobbaExt ρ0) ρ = lowIndex (T.coeffB b) ρ ∧
      T.highIdx (b : T.RobbaExt ρ0) ρ = highIndex (T.coeffB b) ρ := by
  have hη : 0 < (ρ0 - ρ) / 2 := by linarith [h.2]
  refine T.idx_eq_of_approx hb h hη (by linarith [h.2]) fun σ _ _ => ?_
  rw [sub_self, extNorm_zero]
  exact T.extNorm_pos hb σ
end GroundTheory.PAdicHodge.TeichLift
