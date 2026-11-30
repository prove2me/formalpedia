-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.utInv_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:40:40.224133+00:00
-- url     : https://prove2.me/submissions/2108369f-148d-458e-acb6-1efb6bcc599c

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Theorems.hex_20.hex_79.Thm_Formalism_FourierDecayAlt_P_PBM_eQ_mp
import Theorems.hex_1a.hex_6b.Thm_Formalism_FourierDecayAlt_P_PBM_upper_inv_mem
import Theorems.hex_c5.hex_ad.Thm_Formalism_FourierDecayAlt_P_PBM_utInv_eQ
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_05.hex_79.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_mp_vec
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_fa.hex_07.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_cont_upper
import Theorems.hex_e9.hex_c5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_det_UT
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_6f.hex_cf.Thm_PI_StabPairsW_det_UT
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
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.SplitM
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution : ∀ m : ℕ, MeasurePreserving (utInv m) volume volume
  | 0 => by
    have : IsEmpty (G.UT 0) := ⟨fun ⟨⟨a, _⟩, _⟩ => a.elim0⟩
    have : utInv 0 = id := funext fun u => funext fun q => isEmptyElim q
    rw [this]; exact MeasurePreserving.id _
  | j + 1 => by
    have ih := solution j
    have hA : ∀ u1 : G.UT j → ℂ, ‖(-(G.upper u1)⁻¹).det‖ = 1 := by
      intro u1
      have hu := upper_inv_mem u1
      rw [Matrix.det_neg, StabilizerDisintegration.UC.det_UT hu, mul_one]
      simp
    have hg : MeasurePreserving (fun p : (G.UT j → ℂ) × (Fin j → ℂ) => (utInv j p.1, -((G.upper p.1)⁻¹ *ᵥ p.2)))
        volume volume := by
      rw [Measure.volume_eq_prod]
      refine MeasurePreserving.skew_product (f := utInv j) (g := fun u1 v => -((G.upper u1)⁻¹ *ᵥ v)) ih ?_ ?_
      · have hc : Continuous (fun p : (G.UT j → ℂ) × (Fin j → ℂ) => -((G.upper p.1)⁻¹ *ᵥ p.2)) := by
          have h1 : Continuous (fun p : (G.UT j → ℂ) × (Fin j → ℂ) => (G.upper p.1)⁻¹) := by
            have : (fun p : (G.UT j → ℂ) × (Fin j → ℂ) => (G.upper p.1)⁻¹) =
                fun p => (G.upper p.1).adjugate := by
              funext p
              rw [Matrix.inv_def, StabilizerDisintegration.UC.det_UT (StabilizerDisintegration.UC.upper_mem _)]; simp
            rw [this]
            exact (StabilizerDisintegration.UC.cont_upper.comp continuous_fst).matrix_adjugate
          exact (h1.matrix_mulVec continuous_snd).neg
        exact hc.measurable
      · refine Filter.Eventually.of_forall fun u1 => ?_
        have h := mp_vec (-(G.upper u1)⁻¹) (hA u1)
        have e : (fun v : Fin j → ℂ => -((G.upper u1)⁻¹ *ᵥ v)) = fun v => (-(G.upper u1)⁻¹) *ᵥ v := by
          funext v; rw [Matrix.neg_mulVec]
        rw [e]; exact h.map_eq
    have e : utInv (j + 1) = eQ j ∘ (fun p : (G.UT j → ℂ) × (Fin j → ℂ) =>
        (utInv j p.1, -((G.upper p.1)⁻¹ *ᵥ p.2))) ∘ (eQ j).symm := by
      funext u
      obtain ⟨p, rfl⟩ := (eQ j).surjective u
      simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
      exact utInv_eQ p
    rw [e]
    exact (eQ_mp j).comp (hg.comp (eQ_mp j).symm)
end Formalism.FourierDecayAlt.P.PBM
