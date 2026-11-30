-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_chernCoeff_transition_b180134b6f1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:38:55.975344+00:00
-- url     : https://prove2.me/submissions/717dc331-d89b-4abc-92af-f706b07903ee

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_df.hex_63.Thm_P2M_GroundTheory_Heights__Heights_CP_chernForm_transition_63ae19d2cbe5
import Theorems.hex_68.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_CP_fderiv_transition_single_e0b33e719d42
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


attribute [local simp] GroundTheory.Heights₂.Heights.CP.liftCLM_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (i j : Fin (N + 1)) {z : Fin N → ℂ} (hz : chartVec i z j ≠ 0) :
    chernCoeff i z = (transitionJac i j z)ᵀ * chernCoeff j (transition i j z) *
      (transitionJac i j z).map conj := by
  ext b d
  have h := chernForm_transition i j hz (Pi.single b 1) (Pi.single d 1)
  simp only [fderiv_transition_single] at h
  simp [Pi.single_apply] at h
  rw [h, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end GroundTheory.Heights₂.Heights.CP
