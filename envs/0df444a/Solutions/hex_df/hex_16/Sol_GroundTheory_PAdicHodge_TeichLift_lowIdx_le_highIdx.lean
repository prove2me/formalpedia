-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.lowIdx_le_highIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:38:18.573721+00:00
-- url     : https://prove2.me/submissions/74b78d4f-7c50-4528-bb8d-4d9f261d06e1

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Theorems.hex_75.hex_05.Thm_GroundTheory_PAdicHodge_TeichLift_lowIdx_eq_approx
import Theorems.hex_65.hex_36.Thm_GroundTheory_PAdicHodge_TeichLift_highIdx_eq_approx
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_le_highIndex
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_a0.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_eq_zero_of_mul_pow
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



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
theorem _root_.solution (x : T.RobbaExt ρ0) (ρ : ℝ) : T.lowIdx x ρ ≤ T.highIdx x ρ := by
  by_cases hh : x ≠ 0 ∧ 0 < ρ ∧ ρ < ρ0
  · rw [T.lowIdx_eq_approx hh.1 hh.2, T.highIdx_eq_approx hh.1 hh.2]
    set r : Set.Ioc (0 : ℝ) ρ0 := ⟨ρ, hh.2.1, hh.2.2.le⟩
    have hc0 := T.coe_ne_zero_of_approx (T.approx_spec hh.1 hh.2 r le_rfl (mid_rad hh.2).2.2.le)
    refine lowIndex_le_highIndex hh.2.1 (T.convergesAt_rad ρ0 _ r) fun h0 => ?_
    obtain ⟨N, y, hy⟩ := IsLocalization.Away.surj T.π ((T.approx hh.1 hh.2 : T.Econ ρ0) : T.B)
    have hy0 : y ≠ 0 := by rintro rfl; exact hc0 (T.eq_zero_of_mul_pow (by rw [hy, map_zero]))
    rw [T.coeffB_eq hy] at h0
    apply hy0
    refine (T.zcoeff_eq_zero_iff y).1 (funext fun k => ?_)
    have := congrFun h0 (k - N)
    simpa using this
  · rw [lowIdx, highIdx, dif_neg hh, dif_neg hh]
end GroundTheory.PAdicHodge.TeichLift
