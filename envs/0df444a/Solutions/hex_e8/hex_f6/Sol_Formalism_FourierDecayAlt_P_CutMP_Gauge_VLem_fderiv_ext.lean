-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.fderiv_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:20:17.368253+00:00
-- url     : https://prove2.me/submissions/db9d500c-fa0e-45ab-a346-cb45d55c64bc

import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_63.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGRawSmooth
import Definitions.hex_eb.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeVLem
import Theorems.hex_52.hex_44.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_muZ_glev
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_4f.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_raw_gauge_smoothness_holds
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_13.hex_28.Thm_Formalism_FourierDecayAlt_P_Qx3_fam_differentiableAt
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
theorem _root_.solution (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (hk : 2 ≤ P.k) (he : IsFrameB P Bs e)
    {Dc : (Fin P.r → ℂ) → Set (Q.Mx P.k P.r)} {Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)} (hΦ : FamR P Bs Dc Φ)
    (ρ : M.Ty P) (q : MA.Qp P.r P.TT) (d : Fin P.r → ℂ) :
    fderiv ℝ (MA.ext (rawR P Bs.μsec e Φ ρ)) q.1 (d, 0) =
      ((wR P.k P.TT q.1.2 : ℝ) : ℂ) * inner ℂ (B.hsVec (e ρ q.1.2))
        (B.hsVec (fderiv ℝ (fun c' => Φ c' (NF.muZ P.k P.r Bs.μsec q.1.2)) q.1.1 d)) := by
  have hu := raw_gauge_smoothness_holds Wp Wq P Bs hpl hk e he Dc Φ hΦ ρ
  have hdiff : DifferentiableAt ℝ (MA.ext (rawR P Bs.μsec e Φ ρ)) q.1 := MA.ext_smooth_diff hu q.1 q.2
  have hι : HasFDerivAt (fun c' : Fin P.r → ℂ => ((c', q.1.2) : MA.E P.r))
      (ContinuousLinearMap.inl ℝ (Fin P.r → ℂ) ℂ) q.1.1 := hasFDerivAt_prodMk_left q.1.1 q.1.2
  have hcomp : HasFDerivAt (fun c' : Fin P.r → ℂ => MA.ext (rawR P Bs.μsec e Φ ρ) (c', q.1.2))
      ((fderiv ℝ (MA.ext (rawR P Bs.μsec e Φ ρ)) q.1).comp (ContinuousLinearMap.inl ℝ (Fin P.r → ℂ) ℂ)) q.1.1 :=
    by
      have h0 : HasFDerivAt (MA.ext (rawR P Bs.μsec e Φ ρ)) (fderiv ℝ (MA.ext (rawR P Bs.μsec e Φ ρ)) q.1)
          ((fun c' : Fin P.r → ℂ => ((c', q.1.2) : MA.E P.r)) q.1.1) := hdiff.hasFDerivAt
      have := h0.comp q.1.1 hι
      exact this
  have hopen : ∀ᶠ c' in nhds q.1.1, ((c', q.1.2) : MA.E P.r) ∈ MA.Qset P.r P.TT :=
    hι.continuousAt.preimage_mem_nhds ((MA.Qset_open _ _).mem_nhds q.2)
  set m := NF.muZ P.k P.r Bs.μsec q.1.2 with hm
  set v := B.hsVec (e ρ q.1.2) with hv
  let Lr : (Wq →L[ℂ] Wp) →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap (Lin v)).restrictScalars ℝ
  have hLr : ∀ A, Lr A = inner ℂ v (B.hsVec A) := fun A => rfl
  have heq : (fun c' : Fin P.r → ℂ => MA.ext (rawR P Bs.μsec e Φ ρ) (c', q.1.2)) =ᶠ[nhds q.1.1]
      fun c' => ((wR P.k P.TT q.1.2 : ℝ) : ℂ) * Lr (Φ c' m) := by
    filter_upwards [hopen] with c' hc'
    simp only [MA.ext, hc', dif_pos, rawR, hLr, hv, hm]
  have hd : DifferentiableAt ℝ (fun c' => Φ c' m) q.1.1 :=
    Formalism.FourierDecayAlt.P.Qx3.fam_differentiableAt (x := (q.1.1, m)) hΦ.2.2.2.1 ⟨q.2.1, hΦ.2.2.1 q⟩ (muZ_glev hpl q)
  have hg : HasFDerivAt (fun c' => ((wR P.k P.TT q.1.2 : ℝ) : ℂ) * Lr (Φ c' m))
      (((wR P.k P.TT q.1.2 : ℝ) : ℂ) • Lr.comp (fderiv ℝ (fun c' => Φ c' m) q.1.1)) q.1.1 :=
    (Lr.hasFDerivAt.comp q.1.1 hd.hasFDerivAt).const_mul _
  have h1 : fderiv ℝ (MA.ext (rawR P Bs.μsec e Φ ρ)) q.1 (d, 0) =
      fderiv ℝ (fun c' : Fin P.r → ℂ => MA.ext (rawR P Bs.μsec e Φ ρ) (c', q.1.2)) q.1.1 d := by
    rw [hcomp.fderiv]
    rfl
  rw [h1, heq.fderiv_eq, hg.fderiv]
  rfl
end Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
