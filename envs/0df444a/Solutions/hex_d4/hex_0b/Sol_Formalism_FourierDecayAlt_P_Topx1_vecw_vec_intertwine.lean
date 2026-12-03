-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_vec_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:23:59.278584+00:00
-- url     : https://prove2.me/submissions/d9226f29-a329-4ddb-979b-e5ff7e735c11

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_ad.hex_85.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_conj_mem
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_3f.hex_f0.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_exE
import Theorems.hex_a9.hex_f5.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_orbJ_pt
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_ca.hex_3c.Thm_Formalism_FourierDecayAlt_P_isotropic_vectors_linear_indep
import Theorems.hex_8f.hex_b5.Thm_Formalism_FourierDecayAlt_P_ptG_spec
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_81.hex_b6.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_one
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution (S : B.RealPlaceData k r Wp Wq) {ν' : Fin (2 * r + k + 1) → ℂ} {m₀ : B.Mat k r}
    (hbase : D.IsBaseFrame S ν' m₀) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (p : C.LPt)
    {hB : B.Mat k r} (hhB : hB ∈ UWset k r S.z') (hBν : hB *ᵥ ν' = ν') :
    (S.π (m₀ * hB * m₀⁻¹)).comp ((D.vecV S ν' m₀ F p).comp (S.π' hB⁻¹)) = D.vecV S ν' m₀ F p := by
  by_cases h : D.IsLocPt p (r + 1) ∧ 0 < D.ptG (Tz k r S.z * Tz k r S.z') r p
  · obtain ⟨σ, hE⟩ := Dx2.VV.exE S ν' m₀ hbase p h.1 h.2
    obtain ⟨hγe, hZe, hDe, hσU, hE3, hE2⟩ := hE
    rw [isotropic_vectors_linear_indep k r Wp Wq S ν' m₀ F p h.1 (m₀ * σ) hbase h.2 hγe hZe hDe]
    have hpos : 0 < Gf k r S.z S.z' (m₀ * σ) := by
      rw [← ptG_spec k r S.z S.z' p _ h.1 hZe]; exact h.2
    have hA := vecw_conj_mem S hbase hhB
    have h1 := Dx2.VV.orbJ_pt S p h.1 hγe hZe hpos hA WeylGroupFacts.mem_n_one (fun b => Matrix.one_mulVec _) hhB
      WeylGroupFacts.mem_n_one (fun b => Matrix.one_mulVec _) F
    have hcomm : σ * hB = hB * σ := hE2 hB hhB.1 (fun a => hhB.2.1 a) hhB.2.2 hBν
    have um := WeylGroupFacts.isUnit_of_uh hbase.2.2.2.1.1
    have uB := WeylGroupFacts.isUnit_of_uh hhB.1
    have hfix : (m₀ * hB * m₀⁻¹ * 1)⁻¹ * (m₀ * σ) * (hB * 1) = m₀ * σ := by
      rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ um]
      calc m₀ * (hB⁻¹ * m₀⁻¹) * (m₀ * σ) * hB = m₀ * hB⁻¹ * (m₀⁻¹ * m₀) * (σ * hB) := by
            simp only [Matrix.mul_assoc]
        _ = m₀ * (hB⁻¹ * hB) * σ := by
            rw [Matrix.nonsing_inv_mul _ um, hcomm]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = m₀ * σ := by rw [Matrix.nonsing_inv_mul _ uB, Matrix.mul_one]
    rw [hfix] at h1
    exact h1
  · unfold D.vecV
    rw [dif_neg h]
    ext v
    simp
end Formalism.FourierDecayAlt.P.Topx1
