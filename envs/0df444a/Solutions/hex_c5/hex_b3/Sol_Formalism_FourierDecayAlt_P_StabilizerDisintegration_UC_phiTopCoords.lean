-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.phiTopCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:12.780709+00:00
-- url     : https://prove2.me/submissions/d693e0d0-de12-400f-b6d4-480d6643c30a

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_8a.hex_5f.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_permutationMatrix_mul_apply
import Theorems.hex_0f.hex_eb.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_permutationMatrix_mul_lowerUnipotent
import Theorems.hex_19.hex_2b.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_conj_lowW
import Theorems.hex_be.hex_76.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_subS_eq
import Theorems.hex_54.hex_de.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_supS_eq
import Theorems.hex_49.hex_7d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_psi_conj
import Theorems.hex_fd.hex_6a.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_psi_star
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_8c.hex_67.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_cornerA_zero
import Theorems.hex_51.hex_49.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_cornerB_zero
import Theorems.hex_5e.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_dropE_mp
import Theorems.hex_c6.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_probT
import Theorems.hex_12.hex_be.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_psi_add
import Theorems.hex_52.hex_19.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_reindex_mp
import Theorems.hex_94.hex_a2.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_zj_zero
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9d.hex_fd.Thm_Formalism_FourierDecayAlt_P_Ux2_permutationMatrix_mul_apply
import Theorems.hex_ae.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux2_supS_eq
import Theorems.hex_c4.hex_8b.Thm_Formalism_FourierDecayAlt_P_Ux5_permutationMatrix_mul_apply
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
theorem _root_.solution : PhiTopCoords := by
  intro m σ w d d' V _ _ Φ hd' hM
  have hcol : ∀ a, w a = σ.symm a ∧ d' a = d a := by
    intro a
    have e := congrFun (congrFun hM (w a)) a
    simp only [C2.monoP, Matrix.of_apply, if_true] at e
    rw [U.hMat, permutationMatrix_mul_apply, Matrix.diagonal_apply] at e
    by_cases h : σ (w a) = a
    · refine ⟨?_, ?_⟩
      · rw [Equiv.eq_symm_apply]; exact h
      · rw [h, if_pos rfl] at e; exact e.symm
    · rw [if_neg h] at e; exact absurd e.symm (hd' a)
  have hw : w = σ.symm := Equiv.ext fun a => (hcol a).1
  have hdd : d' = d := funext fun a => (hcol a).2
  subst hw hdd
  unfold U.PhiTop

  set g : (U.LW σ → ℂ) × (G.UT m → ℂ) → V := fun y =>
    (G.psi U.betaU (U.subS (U.wP σ * U.lowW σ y.1 * (U.wP σ)⁻¹)) * G.psi U.betaU (U.supS (G.upper y.2))) •
      Φ (U.headH σ d' y.1 y.2) with hg
  have hT := Dx2.SL.probT m
  have h1 : (fun η : U.XiH m 0 σ => U.psiH U.betaU σ η • Φ (U.ZjH σ d' η (fun x => x.elim0))) =
      g ∘ Dx2.SL.dropE ((Fin 0 → Fin m → ℂ) × (Fin m → Fin 0 → ℂ)) ((U.LW σ → ℂ) × (G.UT m → ℂ)) := by
    funext η
    obtain ⟨⟨a0, b0⟩, v, u⟩ := η
    simp only [Function.comp_apply, Dx2.SL.dropE, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hg, U.psiH, U.ZjH,
      Dx2.SL.zj_zero, Dx2.SL.cornerA_zero, Dx2.SL.cornerB_zero, add_zero, Dx2.SL.psi_add]
  have e1 : ∫ η : U.XiH m 0 σ, U.psiH U.betaU σ η • Φ (U.ZjH σ d' η (fun x => x.elim0)) ∂(U.muXiH m 0 σ) =
      ∫ y, g y := by
    rw [h1]
    unfold U.muXiH
    rw [Measure.volume_eq_prod]
    exact (Dx2.SL.dropE_mp _ _ volume volume).integral_comp' g
  rw [e1]

  set e : ((C2.LPidx σ.symm → ℂ) × (G.UT m → ℂ)) ≃ᵐ ((U.LW σ → ℂ) × (G.UT m → ℂ)) :=
    MeasurableEquiv.prodCongr (Dx2.SL.reE (iota σ).symm) (MeasurableEquiv.refl _) with he
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (Dx2.SL.reindex_mp (iota σ).symm).prod (MeasurePreserving.id _)
  rw [← hmp.integral_comp' g]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  obtain ⟨y, u⟩ := q
  simp only [hg, he, MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map,
    Dx2.SL.reE, MeasurableEquiv.refl_apply, Equiv.coe_fn_mk]
  rw [conj_lowW, psi_conj, supS_eq, psi_star, ← subS_eq]
  congr 1
  have : U.headH σ d' (fun l => y ((iota σ).symm l)) u = lowP σ.symm y * C2.monoP σ.symm d' * G.upper u := by
    rw [U.headH, permutationMatrix_mul_lowerUnipotent, ← hM, U.hMat]
    simp only [Matrix.mul_assoc]
  exact congrArg Φ this
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
