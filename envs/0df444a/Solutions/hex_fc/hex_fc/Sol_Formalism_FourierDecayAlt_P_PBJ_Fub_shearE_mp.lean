-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.shearE_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:47:19.602633+00:00
-- url     : https://prove2.me/submissions/84bf4bae-bdd7-46d0-9b1d-b6e1aac3a4fd

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_63.hex_52.Thm_P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fa_mp__60cfeb385a26
import Theorems.hex_bd.hex_27.Thm_P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fb_mp__354baa6230c2
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_71.hex_1b.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_det_inv_low
import Theorems.hex_35.hex_20.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_det_inv_up
import Theorems.hex_62.hex_9e.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_normSq_det_wP
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ae.hex_bc.Thm_Formalism_FourierDecayAlt_P_Ux2_permutationMatrix_inv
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
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution : MeasurePreserving (shearE σh σb) volume volume := by
  have hx : ∀ x : (U.LW σh → ℂ) × (G.UT p → ℂ), MeasurePreserving (shF σh σb x) volume volume := by
    intro x
    have hN : Complex.normSq (((U.lowW σh x.1)⁻¹ * (U.wP σh)⁻¹)).det = 1 := by
      rw [Matrix.det_mul, Dx2.SL.det_inv_low, one_mul, Ux2.permutationMatrix_inv, Dx2.SL.normSq_det_wP]
    have hM : Complex.normSq ((G.upper x.2)⁻¹).det = 1 := by rw [Dx2.SL.det_inv_up]; simp
    exact (fa_mp' σb _ hN).prod (fb_mp' _ hM)
  have s1 : SFinite (volume : Measure ((U.LW σh → ℂ) × (G.UT p → ℂ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have i1 : SigmaFinite (volume : Measure (Fin s → Fin p → ℂ)) := inferInstance
  have i2 : SigmaFinite (volume : Measure (Fin p → Fin s → ℂ)) := inferInstance
  have s2 : SFinite (volume : Measure ((Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod (α := (U.LW σh → ℂ) × (G.UT p → ℂ))]
  exact MeasurePreserving.skew_product (f := id) (MeasurePreserving.id _) (cont_shF σh σb).measurable
    (Filter.Eventually.of_forall fun x => (hx x).map_eq)
end Formalism.FourierDecayAlt.P.PBJ.Fub
