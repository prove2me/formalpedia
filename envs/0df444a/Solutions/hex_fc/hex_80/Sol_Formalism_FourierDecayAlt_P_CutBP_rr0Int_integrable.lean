-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.rr0Int_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:29:33.462102+00:00
-- url     : https://prove2.me/submissions/1b3dc36b-785e-4009-98c1-77296a961644

import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L2BoundAtBuiltPlaceHolds
import Definitions.hex_3d.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnTrSmooth
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_6b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOpenDomain
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_4b.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDomCutInt
import Theorems.hex_9a.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutBP_jgq_continuousOn
import Theorems.hex_b3.hex_85.Thm_Formalism_FourierDecayAlt_P_CutBP_aesm_weight_smul
import Theorems.hex_58.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_pow
import Theorems.hex_77.hex_5c.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_pow
import Theorems.hex_af.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_En_coefficient_vector_in_L2_class
import Theorems.hex_40.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_En_hsVec_contDiff
import Theorems.hex_6b.hex_72.Thm_Formalism_FourierDecayAlt_P_CutMP_En_inCC_fold
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_pow
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_89.hex_1c.Thm_Formalism_FourierDecayAlt_P_b_any_of_xi
import Theorems.hex_b7.hex_aa.Thm_P2M_Formalism_FourierDecayAlt_P_JCTx2_bcWeight_nonneg__651e5d566309
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (p : KB.Pl P Wp Wq) (w : List C.Letter) {A : ℝ} {H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hAB : B.AB P.k P.r ≤ A) (hT : JF.TransportedAlt P.k P.r A 0)
    (hH : ∀ j : ℕ, j ≤ 5 + (2 * P.r + P.k + 1) * w.length → B.InCC A j H) :
    Integrable (levelZeroRadialIntegral p w H) := by
  set D := p.T.base with hD
  set K := Formalism.FourierDecayAlt.P.CutMP.En.foldCV P.k P.r (M.sgn P p.l0) w H with hK
  have hKj : ∀ j ≤ 5, B.InCC A j K := fun j hj =>
    Formalism.FourierDecayAlt.P.CutMP.En.inCC_fold Formalism.FourierDecayAlt.P.CutMP.En.coefficient_vector_in_L2_class A (M.sgn P p.l0) H w j (hH _ (by omega))
  have hHj : ∀ j ≤ 5, B.InCC A j H := fun j hj => hH j (by omega)
  obtain ⟨_, _, _, hB1, _⟩ := Formalism.FourierDecayAlt.P.b_any_of_xi P.k P.r Wp Wq D A hAB
  obtain ⟨C0, hC0⟩ := hB1
  obtain ⟨cH, hcH⟩ := hHj 4 (by norm_num)
  obtain ⟨cK, hcK⟩ := hKj 4 (by norm_num)
  have hNH := (hC0 H H cH cH (hHj 5 le_rfl) (hHj 5 le_rfl) hcH hcH).1
  have hNK := (hC0 K K cK cK (hKj 5 le_rfl) (hKj 5 le_rfl) hcK hcK).1
  have cH' := jgq_continuousOn D hT (hHj 0 (by norm_num))
  have cK' := jgq_continuousOn D hT (hKj 0 (by norm_num))
  set W := bcWeight P.k P.r (Tz P.k P.r D.z) (Tz P.k P.r D.z') with hW
  have hW0 : ∀ q, 0 ≤ W q := fun q => Formalism.FourierDecayAlt.P.JCTx2.bcWeight_nonneg' _ _ q
  have hcv := Formalism.FourierDecayAlt.P.CutMP.En.hsVec_contDiff (V := Wp) (W := Wq)
  have ca : ContinuousOn (fun q => B.hsVec (B.JF D H (B.gq D q))) (JF.QDom P.k P.r D.z D.z') :=
    hcv.continuous.comp_continuousOn cH'
  have cb : ContinuousOn (fun q => B.hsVec (B.JF D K (B.gq D q))) (JF.QDom P.k P.r D.z D.z') :=
    hcv.continuous.comp_continuousOn cK'
  have hform : levelZeroRadialIntegral p w H = fun q => W q • inner ℂ (B.hsVec (B.JF D H (B.gq D q)))
      (B.hsVec (B.JF D K (B.gq D q))) := by
    funext q
    rw [Complex.real_smul]
    rfl
  have hm : AEStronglyMeasurable (levelZeroRadialIntegral p w H) volume := by
    rw [hform]; exact aesm_weight_smul D (ca.inner cb)
  refine ⟨hm, ?_⟩

  have ma : AEMeasurable (fun q => ENNReal.ofReal (W q * ‖B.hsVec (B.JF D H (B.gq D q))‖ ^ 2)) volume := by
    have := (aesm_weight_smul D ((ca.norm.pow 2))).aemeasurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable (this.congr (ae_of_all _ fun q => rfl))
  have hle : ∀ q, ‖levelZeroRadialIntegral p w H q‖ₑ ≤ ENNReal.ofReal (W q * ‖B.hsVec (B.JF D H (B.gq D q))‖ ^ 2) +
      ENNReal.ofReal (W q * ‖B.hsVec (B.JF D K (B.gq D q))‖ ^ 2) := by
    intro q
    rw [hform, ← ofReal_norm, ← ENNReal.ofReal_add (mul_nonneg (hW0 q) (sq_nonneg _))
      (mul_nonneg (hW0 q) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    set a := ‖B.hsVec (B.JF D H (B.gq D q))‖
    set b := ‖B.hsVec (B.JF D K (B.gq D q))‖
    have hi : ‖inner ℂ (B.hsVec (B.JF D H (B.gq D q))) (B.hsVec (B.JF D K (B.gq D q)))‖ ≤ a * b :=
      norm_inner_le_norm _ _
    rw [norm_smul, Real.norm_of_nonneg (hW0 q)]
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have h2 : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    nlinarith [hW0 q, mul_le_mul_of_nonneg_left (hi.trans h2) (hW0 q)]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_add_left' ma]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · exact lt_top_iff_ne_top.2 hNH
  · exact lt_top_iff_ne_top.2 hNK
end Formalism.FourierDecayAlt.P.CutBP
