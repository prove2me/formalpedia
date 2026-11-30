-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.radSeq_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:39.296592+00:00
-- url     : https://prove2.me/submissions/cb3203c2-7d15-4e4c-a8a5-8bd512f14990

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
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
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) (ρ : Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    (F.radSeq ρ t : ℝ) ≤ (ρ : ℝ) ^ (t + 1) := by
  induction t with
  | zero => simp [radSeq]
  | succ t ih =>
    have h0 : (0 : ℝ) ≤ F.radSeq ρ t := (F.radSeq ρ t).2.1.le
    have h1 : (F.radSeq ρ t : ℝ) ≤ 1 := (F.radSeq ρ t).2.2.le
    change (F.radSeq ρ t : ℝ) ^ p ^ F.a ≤ _
    calc (F.radSeq ρ t : ℝ) ^ p ^ F.a ≤ (F.radSeq ρ t : ℝ) ^ 2 :=
          pow_le_pow_of_le_one h0 h1 (F.two_le_q ha)
      _ = (F.radSeq ρ t : ℝ) * F.radSeq ρ t := sq _
      _ ≤ (ρ : ℝ) ^ (t + 1) * ρ := mul_le_mul ih (F.radSeq_le ρ t) h0 (pow_nonneg ρ.2.1.le _)
      _ = (ρ : ℝ) ^ (t + 1 + 1) := (pow_succ _ _).symm
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
