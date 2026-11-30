-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.twistFrob_res_untwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:58:01.321692+00:00
-- url     : https://prove2.me/submissions/d670a760-2825-4c6c-ab40-e4c3d8fc8341

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Theorems.hex_ab.hex_ef.Thm_GroundTheory_PAdicHodge_TeichLift_piE_mul_piInvE
import Theorems.hex_71.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_res_piE
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_0e.hex_c6.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extFrob_res_extFrobSymm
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
variable {F}
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1)
    (w : Fin n → T.RobbaExt ρ) :
    F.twistFrob A N ρ (F.powRadius_le_self ρ)
        (fun i => T.res (F.le_rootRadius ρ) (F.untwist A' N w i)) =
      fun i => T.res (F.powRadius_le_self ρ) (w i) := by
  funext i
  simp only [twistFrob, untwist]
  have h1 : ∀ j, F.extFrob ρ (T.res (F.le_rootRadius ρ) (F.extFrobSymm ρ
      (T.piE ρ ^ N * (A'.mulVec w) j))) =
      T.res (F.powRadius_le_self ρ) (T.piE ρ ^ N * (A'.mulVec w) j) := fun j =>
    F.extFrob_res_extFrobSymm _ _ _
  simp only [h1, ← map_mul, ← map_sum]
  have h2 : ∑ j, A i j * (T.piE ρ ^ N * (A'.mulVec w) j) = T.piE ρ ^ N * w i := by
    have : ∑ j, A i j * (T.piE ρ ^ N * (A'.mulVec w) j) =
        T.piE ρ ^ N * (A.mulVec (A'.mulVec w)) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  rw [h2, map_mul, map_pow, res_piE, ← mul_assoc, ← mul_pow, mul_comm (T.piInvE _),
    piE_mul_piInvE, one_pow, one_mul]
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
