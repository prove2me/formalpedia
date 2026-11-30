-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.upper_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:11:29.92961+00:00
-- url     : https://prove2.me/submissions/a85524dd-6f29-4fce-b92f-1dc3cdc19381

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_5b.hex_17.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_cc
import Theorems.hex_bc.hex_1d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_cn
import Theorems.hex_18.hex_14.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_nc
import Theorems.hex_7b.hex_4f.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_nn
import Theorems.hex_6a.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_cc
import Theorems.hex_1c.hex_e6.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_cn
import Theorems.hex_60.hex_9e.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_nc
import Theorems.hex_ff.hex_89.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_nn
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable (p s)
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution (u : G.UT (p + s) → ℂ) :
    G.upper u = U.blk2 (G.upper (u1 p s u)) (Bm p s u) 0 (G.upper (u2 p s u)) := by
  ext a b
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      rw [Dx2.SL.b_cc]; simp only [G.upper, Matrix.add_apply, Dx2.SL.one_cc, G.strictUpper, Matrix.of_apply]
      congr 1
    | right j =>
      rw [Dx2.SL.b_cn]; simp only [G.upper, Matrix.add_apply, Dx2.SL.one_cn, G.strictUpper, Matrix.of_apply, zero_add]
      rw [dif_pos (show Fin.castAdd s i < Fin.natAdd p j from show i.val < p + j.val by omega)]; rfl
  | right i =>
    induction b using Fin.addCases with
    | left j =>
      rw [Dx2.SL.b_nc]; simp only [G.upper, Matrix.add_apply, Dx2.SL.one_nc, G.strictUpper, Matrix.of_apply,
        zero_add, Matrix.zero_apply]
      rw [dif_neg]; intro h; have : p + i.val < j.val := h; omega
    | right j =>
      rw [Dx2.SL.b_nn]; simp only [G.upper, Matrix.add_apply, Dx2.SL.one_nn, G.strictUpper, Matrix.of_apply]
      congr 1
      by_cases h : i < j
      · rw [dif_pos h, dif_pos (show Fin.natAdd p i < Fin.natAdd p j from show p + i.val < p + j.val by
          have : i.val < j.val := h; omega)]; rfl
      · rw [dif_neg h, dif_neg (show ¬ (Fin.natAdd p i < Fin.natAdd p j) from fun h' => h (show i.val < j.val by
          have : p + i.val < p + j.val := h'; omega))]
end Formalism.FourierDecayAlt.P.PBJ.Fub
