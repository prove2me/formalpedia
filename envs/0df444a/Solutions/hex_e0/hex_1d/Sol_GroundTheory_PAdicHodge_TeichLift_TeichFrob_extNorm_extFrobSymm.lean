-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_extFrobSymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:23.076445+00:00
-- url     : https://prove2.me/submissions/26981e91-a9d6-4121-bef6-74bbd5df0b20

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Theorems.hex_a5.hex_1b.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_continuous_extFrobSymm
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_c7.hex_fc.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_coeffB_toB
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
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


attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (τ : Set.Ioo (0 : ℝ) 1) (r : Set.Ioc (0 : ℝ) (F.rootRadius τ))
    (x : T.RobbaExt τ) :
    T.extNorm (F.rootRadius τ) r (F.extFrobSymm τ x) ^ p ^ F.a = T.extNorm τ (F.powRadRoot r) x := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (((T.continuous_extNorm r).comp (F.continuous_extFrobSymm τ)).pow _)
      (T.continuous_extNorm _)
  | ih b =>
    rw [F.extFrobSymm_coe, extNorm_coe, extNorm_coe, coe_econFrobSymm, coe_powRadRoot]
    have hc := T.convergesAt_rad _ (F.econFrobSymm τ b) r
    rw [coe_econFrobSymm] at hc
    have := F.gaussNorm_coeffB_toB r.2.1 (rad_lt_one _ r) hc
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
