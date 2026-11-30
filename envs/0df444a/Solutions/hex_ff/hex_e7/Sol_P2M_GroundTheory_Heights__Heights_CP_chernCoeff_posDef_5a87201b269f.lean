-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_chernCoeff_posDef_5a87201b269f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:08.614058+00:00
-- url     : https://prove2.me/submissions/274f024e-5b68-4fdc-ad26-1615312e62fe

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Theorems.hex_c1.hex_14.Thm_P2M_GroundTheory_Heights__Heights_normSqSum_nonneg_226d948ae638
import Theorems.hex_82.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d
import Theorems.hex_19.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_apply_d58b00a60436
import Theorems.hex_c2.hex_61.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_quadForm_5c9c0f3655c5
import Theorems.hex_95.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_CP_norm_dotProduct_sq_le_c9bd8155ad84
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_14.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_normSq2_pos_5a882eb0f096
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (i : Fin (N + 1)) (z : Fin N → ℂ) : (chernCoeff i z).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext j k
    simp only [Matrix.conjTranspose_apply, chernCoeff_apply, Matrix.one_apply]
    by_cases h : j = k
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h, mul_comm]
  · intro x hx
    rw [chernCoeff_quadForm, Complex.zero_lt_real]
    have hX : 0 < ∑ j, ‖x j‖ ^ 2 := normSq2_pos hx
    have hCS := norm_dotProduct_sq_le z x
    have hS := one_add_normSqSum_pos z
    have hS0 := normSqSum_nonneg z
    refine mul_pos (by positivity) ?_
    rw [sub_pos, inv_mul_lt_iff₀ hS]
    nlinarith
end GroundTheory.Heights₂.Heights.CP
