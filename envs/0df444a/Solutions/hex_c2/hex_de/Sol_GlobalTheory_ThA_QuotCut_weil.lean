-- Prove2me | solution 1 for GlobalTheory.ThA.QuotCut.weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:20:06.34859+00:00
-- url     : https://prove2.me/submissions/20e7e1ca-3fc5-4c89-a75c-1a7a3c026b29

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_16.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrbQuotWithDensity
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.QnWCellW.cN_val
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.FourierDecayAlt.P.Dx2.OrbJ
namespace GlobalTheory.ThA.QuotCut
private lemma continuous_of_symm_of_continuous {X : Type*} [TopologicalSpace X] {n : ℕ} {F : X → Matrix (Fin n) (Fin n) ℂ}
    (hF : Continuous F) : Continuous (fun y => (Matrix.of.symm (F y) : Fin n → Fin n → ℂ)) :=
  continuous_pi fun i => continuous_pi fun j => hF.matrix_elem i j
private lemma measurable_inv_apply_of_measurable_entries {n : ℕ} :
    Measurable (fun a : Fin n → Fin n → ℂ => (Matrix.of.symm ((Matrix.of a)⁻¹) : Fin n → Fin n → ℂ)) := by
  have hc : Continuous (fun a : Fin n → Fin n → ℂ => Matrix.of a) := continuous_id
  have hdet : Measurable (fun a : Fin n → Fin n → ℂ => ((Matrix.of a).det)⁻¹) :=
    hc.matrix_det.measurable.inv
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have e : (fun a : Fin n → Fin n → ℂ => (Matrix.of.symm ((Matrix.of a)⁻¹) : Fin n → Fin n → ℂ) i j)
      = fun a => ((Matrix.of a).det)⁻¹ * (Matrix.of a).adjugate i j := by
    funext a
    show ((Matrix.of a)⁻¹) i j = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact hdet.mul (hc.matrix_adjugate.matrix_elem i j).measurable
private lemma measurable_mul_apply_of_measurable_entries {n : ℕ} : Measurable (fun q : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) =>
    (Matrix.of.symm (Matrix.of q.1 * Matrix.of q.2) : Fin n → Fin n → ℂ)) := by
  have h1 : Continuous (fun q : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of q.1) := continuous_fst
  have h2 : Continuous (fun q : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of q.2) := continuous_snd
  exact (continuous_of_symm_of_continuous (h1.matrix_mul h2)).measurable
private lemma measurable_actR_of {k r : ℕ} (x : B.Mat k r) :
    Measurable (fun q : Mt k r × B.SS k r => C6.actR x (Matrix.of q.1) q.2) := by
  have ha : Continuous (fun q : Mt k r × B.SS k r => Matrix.of q.1) := continuous_fst
  have h12 : Continuous (fun q : Mt k r × B.SS k r => Matrix.of q.2.1.2) := continuous_snd.fst.snd
  have h22 : Continuous (fun q : Mt k r × B.SS k r => Matrix.of q.2.2.2) := continuous_snd.snd.snd
  have hxi : Continuous (fun _ : Mt k r × B.SS k r => x⁻¹) := continuous_const
  have hxc : Continuous (fun _ : Mt k r × B.SS k r => x) := continuous_const
  have c1 := continuous_of_symm_of_continuous (ha.matrix_mul h12)
  have c2 := continuous_of_symm_of_continuous (((hxi.matrix_mul ha).matrix_mul hxc).matrix_mul h22)
  exact (((continuous_snd.fst.fst).prodMk c1).prodMk ((continuous_snd.snd.fst).prodMk c2)).measurable
private lemma actR_inv_actR {k r : ℕ} (x : B.Mat k r) (hx : IsUnit x.det) (A : B.Mat k r) (hA : IsUnit A.det)
    (q : B.SS k r) : C6.actR x A⁻¹ (C6.actR x A q) = q := by
  obtain ⟨⟨h, n⟩, ⟨h', n'⟩⟩ := q
  have e1 : A⁻¹ * (A * Matrix.of n) = Matrix.of n := Matrix.nonsing_inv_mul_cancel_left _ _ hA
  have e2 : x⁻¹ * A⁻¹ * x * (x⁻¹ * A * x * Matrix.of n') = Matrix.of n' := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hx, Matrix.nonsing_inv_mul_cancel_left _ _ hA,
      Matrix.nonsing_inv_mul_cancel_left _ _ hx]
  show ((h, Matrix.of.symm (A⁻¹ * (A * Matrix.of n))),
      (h', Matrix.of.symm (x⁻¹ * A⁻¹ * x * (x⁻¹ * A * x * Matrix.of n')))) = ((h, n), (h', n'))
  rw [e1, e2]
  rfl
private lemma measurable_of_symm_of {n : ℕ} :
    Measurable fun a : Fin n → Fin n → ℂ => (Matrix.of.symm (Matrix.of a) : Fin n → Fin n → ℂ) :=
  measurable_id
private lemma measurable_of_symm_mul {α : Type*} [MeasurableSpace α] {n : ℕ} {F G : α → Matrix (Fin n) (Fin n) ℂ}
    (hF : Measurable fun a => (Matrix.of.symm (F a) : Fin n → Fin n → ℂ))
    (hG : Measurable fun a => (Matrix.of.symm (G a) : Fin n → Fin n → ℂ)) :
    Measurable fun a => (Matrix.of.symm (F a * G a) : Fin n → Fin n → ℂ) := by
  have hFe : ∀ i l, Measurable fun a => F a i l := fun i l => measurable_pi_iff.mp (measurable_pi_iff.mp hF i) l
  have hGe : ∀ i l, Measurable fun a => G a i l := fun i l => measurable_pi_iff.mp (measurable_pi_iff.mp hG i) l
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  show Measurable fun a => (F a * G a) i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ => (hFe i l).mul (hGe l j)
private lemma lintegral_inv_eq_of_mul_invariant {n : ℕ} (U : Set (Matrix (Fin n) (Fin n) ℂ)) (μR : Measure (Fin n → Fin n → ℂ))
    [SigmaFinite μR] (hne : μR ≠ 0)
    (hU : ∀ᵐ a ∂μR, Matrix.of a ∈ U) (hUu : ∀ a ∈ U, IsUnit a.det)
    (hleft : ∀ a ∈ U, ∀ h : (Fin n → Fin n → ℂ) → ENNReal, Measurable h →
        ∫⁻ b, h (Matrix.of.symm (a * Matrix.of b)) ∂μR = ∫⁻ b, h b ∂μR)
    (hright : ∀ a ∈ U, ∀ h : (Fin n → Fin n → ℂ) → ENNReal, Measurable h →
        ∫⁻ b, h (Matrix.of.symm (Matrix.of b * a)) ∂μR = ∫⁻ b, h b ∂μR)
    (u : (Fin n → Fin n → ℂ) → ENNReal) (hu : Measurable u) :
    ∫⁻ a, u (Matrix.of.symm (Matrix.of a)⁻¹) ∂μR = ∫⁻ a, u a ∂μR := by
  have hm := measurable_mul_apply_of_measurable_entries (n := n)
  have hi := measurable_inv_apply_of_measurable_entries (n := n)
  have key : ∀ g : (Fin n → Fin n → ℂ) → ENNReal, Measurable g → ∀ h : (Fin n → Fin n → ℂ) → ENNReal,
      Measurable h → (∫⁻ b, g b ∂μR) * (∫⁻ a, h a ∂μR)
        = (∫⁻ b, h b ∂μR) * ∫⁻ a, g (Matrix.of.symm (Matrix.of a)⁻¹) ∂μR := by
    intro g hg h hh
    have hmb : ∀ b : Fin n → Fin n → ℂ,
        Measurable fun a : Fin n → Fin n → ℂ => g (Matrix.of.symm (Matrix.of b * (Matrix.of a)⁻¹)) :=
      fun b => hg.comp (measurable_of_symm_mul (F := fun _ : Fin n → Fin n → ℂ => Matrix.of b)
        (G := fun a : Fin n → Fin n → ℂ => (Matrix.of a)⁻¹) measurable_const hi)
    have hmh : ∀ b : Fin n → Fin n → ℂ,
        Measurable fun a : Fin n → Fin n → ℂ => h (Matrix.of.symm (Matrix.of b * Matrix.of a)) :=
      fun b => hh.comp (measurable_of_symm_mul (F := fun _ : Fin n → Fin n → ℂ => Matrix.of b)
        (G := fun a : Fin n → Fin n → ℂ => Matrix.of a) measurable_const measurable_of_symm_of)
    calc (∫⁻ b, g b ∂μR) * (∫⁻ a, h a ∂μR)
        = ∫⁻ b, g b * ∫⁻ a, h a ∂μR ∂μR := (lintegral_mul_const _ hg).symm
      _ = ∫⁻ b, g b * ∫⁻ a, h (Matrix.of.symm (Matrix.of b * Matrix.of a)) ∂μR ∂μR := by
          refine lintegral_congr_ae (hU.mono fun b hb => ?_)
          dsimp only
          rw [hleft _ hb h hh]
      _ = ∫⁻ b, ∫⁻ a, g b * h (Matrix.of.symm (Matrix.of b * Matrix.of a)) ∂μR ∂μR := by
          refine lintegral_congr fun b => ?_
          exact (lintegral_const_mul _ (hmh b)).symm
      _ = ∫⁻ a, ∫⁻ b, g b * h (Matrix.of.symm (Matrix.of b * Matrix.of a)) ∂μR ∂μR := by
          refine lintegral_lintegral_swap ?_
          exact ((hg.comp measurable_fst).mul (hh.comp hm)).aemeasurable
      _ = ∫⁻ a, ∫⁻ b, g (Matrix.of.symm (Matrix.of b * (Matrix.of a)⁻¹)) * h b ∂μR ∂μR := by
          refine lintegral_congr_ae (hU.mono fun a ha => ?_)
          have hua := hUu _ ha
          have hψ : Measurable fun c : Fin n → Fin n → ℂ =>
              g (Matrix.of.symm (Matrix.of c * (Matrix.of a)⁻¹)) * h c :=
            (hg.comp (measurable_of_symm_mul (F := fun c : Fin n → Fin n → ℂ => Matrix.of c)
              (G := fun _ : Fin n → Fin n → ℂ => (Matrix.of a)⁻¹) measurable_of_symm_of measurable_const)).mul hh
          have := hright _ ha _ hψ
          have e : ∀ b : Fin n → Fin n → ℂ,
              Matrix.of.symm (Matrix.of (Matrix.of.symm (Matrix.of b * Matrix.of a)) * (Matrix.of a)⁻¹) = b := by
            intro b
            rw [Equiv.apply_symm_apply, Matrix.mul_nonsing_inv_cancel_right _ _ hua]
            rfl
          simp only [e] at this
          exact this
      _ = ∫⁻ b, ∫⁻ a, g (Matrix.of.symm (Matrix.of b * (Matrix.of a)⁻¹)) * h b ∂μR ∂μR := by
          refine lintegral_lintegral_swap ?_
          exact ((hg.comp (measurable_of_symm_mul
            (F := fun q : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of q.2)
            (G := fun q : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => (Matrix.of q.1)⁻¹)
            measurable_snd (hi.comp measurable_fst))).mul (hh.comp measurable_snd)).aemeasurable
      _ = ∫⁻ b, h b * ∫⁻ a, g (Matrix.of.symm (Matrix.of b * (Matrix.of a)⁻¹)) ∂μR ∂μR := by
          refine lintegral_congr fun b => ?_
          rw [lintegral_mul_const _ (hmb b), mul_comm]
      _ = ∫⁻ b, h b * ∫⁻ a, g (Matrix.of.symm (Matrix.of a)⁻¹) ∂μR ∂μR := by
          refine lintegral_congr_ae (hU.mono fun b hb => ?_)
          have hub := hUu _ hb
          have := hright _ hb _ (hmb b)
          have e : ∀ a : Fin n → Fin n → ℂ,
              Matrix.of.symm (Matrix.of b * (Matrix.of (Matrix.of.symm (Matrix.of a * Matrix.of b)))⁻¹)
                = Matrix.of.symm (Matrix.of a)⁻¹ := by
            intro a
            rw [Equiv.apply_symm_apply, Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left _ _ hub]
          simp only [e] at this
          dsimp only
          rw [this]
      _ = (∫⁻ b, h b ∂μR) * ∫⁻ a, g (Matrix.of.symm (Matrix.of a)⁻¹) ∂μR := lintegral_mul_const _ hh
  obtain ⟨g0, hg0pos, hg0m, hg0lt⟩ := exists_pos_lintegral_lt_of_sigmaFinite μR (ε := 1) one_ne_zero
  have hg0m' : Measurable fun a => (g0 a : ENNReal) := hg0m.coe_nnreal_ennreal
  have htop : (∫⁻ a, (g0 a : ENNReal) ∂μR) ≠ ⊤ := (hg0lt.trans ENNReal.one_lt_top).ne
  have hz : (∫⁻ a, (g0 a : ENNReal) ∂μR) ≠ 0 := by
    intro h0
    rw [lintegral_eq_zero_iff hg0m'] at h0
    have hf : ∀ᵐ a ∂μR, False := h0.mono fun a ha => by
      simp only [Pi.zero_apply, ENNReal.coe_eq_zero] at ha
      exact (hg0pos a).ne' ha
    exact hne (ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hf))
  have K := key u hu _ hg0m'
  rw [mul_comm] at K
  exact ((ENNReal.mul_right_inj hz htop).mp K).symm
end GlobalTheory.ThA.QuotCut
end

set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.FourierDecayAlt.P.Dx2.OrbJ
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.QuotCut
namespace GlobalTheory.ThA.QuotCut
theorem _root_.solution {k r : ℕ} (x : B.Mat k r) (hx : IsUnit x.det) (μR : Measure (Mt k r))
    (hR : B.IsHaarOn (C6.Rset x) μR) (μ : Measure (B.SS k r)) [SFinite μ]
    (hinvμ : ∀ a ∈ C6.Rset x, MeasurePreserving (C6.actR x a) μ μ)
    (Θ : B.SS k r → ENNReal) (hΘ : Measurable Θ)
    (h1 : ∀ᵐ p ∂μ, ∫⁻ a, Θ (C6.actR x (Matrix.of a) p) ∂μR = 1)
    (f : B.SS k r → ENNReal) (hf : Measurable f) :
    ∫⁻ p, f p ∂μ = ∫⁻ p, (∫⁻ a, f (C6.actR x (Matrix.of a) p) ∂μR) ∂(μ.withDensity Θ) := by
  have hRs : ∀ a ∈ C6.Rset x, IsUnit a.det := fun a ha => WeylGroupFacts.isUnit_of_uh ha.1.1
  have : IsFiniteMeasureOnCompacts μR := ⟨fun K hK => hR.finite_compact K hK⟩
  have : SigmaFinite μR := inferInstance
  have hU : ∀ᵐ a ∂μR, Matrix.of a ∈ C6.Rset x := ae_iff.mpr (by exact hR.conc)
  have hact := measurable_actR_of x
  have hleft : ∀ a ∈ C6.Rset x, ∀ h : Mt k r → ENNReal, Measurable h →
      ∫⁻ b, h (Matrix.of.symm (a * Matrix.of b)) ∂μR = ∫⁻ b, h b ∂μR := by
    intro a ha h hh
    have hm : Measurable (fun c : Mt k r => (Matrix.of.symm (a * Matrix.of c) : Mt k r)) :=
      measurable_of_symm_mul (F := fun _ : Mt k r => a) (G := fun c : Mt k r => Matrix.of c) measurable_const measurable_id
    have e : μR.map (fun c : Mt k r => (Matrix.of.symm (a * Matrix.of c) : Mt k r)) = μR := hR.left a ha
    calc ∫⁻ b, h (Matrix.of.symm (a * Matrix.of b)) ∂μR
        = ∫⁻ b, h b ∂(μR.map (fun c : Mt k r => (Matrix.of.symm (a * Matrix.of c) : Mt k r))) :=
          (lintegral_map hh hm).symm
      _ = ∫⁻ b, h b ∂μR := by rw [e]
  have hright : ∀ a ∈ C6.Rset x, ∀ h : Mt k r → ENNReal, Measurable h →
      ∫⁻ b, h (Matrix.of.symm (Matrix.of b * a)) ∂μR = ∫⁻ b, h b ∂μR := by
    intro a ha h hh
    have hm : Measurable (fun c : Mt k r => (Matrix.of.symm (Matrix.of c * a) : Mt k r)) :=
      measurable_of_symm_mul (F := fun c : Mt k r => Matrix.of c) (G := fun _ : Mt k r => a) measurable_id measurable_const
    have e : μR.map (fun c : Mt k r => (Matrix.of.symm (Matrix.of c * a) : Mt k r)) = μR := hR.right a ha
    calc ∫⁻ b, h (Matrix.of.symm (Matrix.of b * a)) ∂μR
        = ∫⁻ b, h b ∂(μR.map (fun c : Mt k r => (Matrix.of.symm (Matrix.of c * a) : Mt k r))) :=
          (lintegral_map hh hm).symm
      _ = ∫⁻ b, h b ∂μR := by rw [e]
  have hF : Measurable fun p => ∫⁻ a, f (C6.actR x (Matrix.of a) p) ∂μR :=
    (hf.comp (hact.comp measurable_swap)).lintegral_prod_right'
  have hfa : ∀ p : B.SS k r, Measurable fun a : Mt k r => f (C6.actR x (Matrix.of a) p) :=
    fun p => hf.comp (hact.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Mt k r => p)))
  have hΘa : ∀ p : B.SS k r, Measurable fun a : Mt k r => Θ (C6.actR x (Matrix.of a) p) :=
    fun p => hΘ.comp (hact.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Mt k r => p)))
  have hΘi : ∀ p : B.SS k r, Measurable fun a : Mt k r => Θ (C6.actR x (Matrix.of a)⁻¹ p) :=
    fun p => hΘ.comp (hact.comp (measurable_inv_apply_of_measurable_entries.prodMk (measurable_const : Measurable fun _ : Mt k r => p)))
  rw [lintegral_withDensity_eq_lintegral_mul _ hΘ hF]
  symm
  calc ∫⁻ p, (Θ * fun p => ∫⁻ a, f (C6.actR x (Matrix.of a) p) ∂μR) p ∂μ
      = ∫⁻ p, ∫⁻ a, Θ p * f (C6.actR x (Matrix.of a) p) ∂μR ∂μ := by
        refine lintegral_congr fun p => ?_
        rw [Pi.mul_apply, lintegral_const_mul _ (hfa p)]
    _ = ∫⁻ a, ∫⁻ p, Θ p * f (C6.actR x (Matrix.of a) p) ∂μ ∂μR := by
        refine lintegral_lintegral_swap ?_
        exact ((hΘ.comp measurable_fst).mul (hf.comp (hact.comp measurable_swap))).aemeasurable
    _ = ∫⁻ a, ∫⁻ p, Θ (C6.actR x (Matrix.of a)⁻¹ p) * f p ∂μ ∂μR := by
        refine lintegral_congr_ae (hU.mono fun a ha => ?_)
        have hmp := hinvμ _ ha
        have hu := hRs _ ha
        have G : Measurable fun p => Θ (C6.actR x (Matrix.of a)⁻¹ p) * f p :=
          (hΘ.comp (hact.comp ((measurable_const : Measurable fun _ : B.SS k r =>
            (Matrix.of.symm (Matrix.of a)⁻¹ : Mt k r)).prodMk measurable_id))).mul hf
        refine Eq.trans ?_ (hmp.lintegral_comp G)
        refine lintegral_congr fun p => ?_
        simp only [actR_inv_actR x hx _ hu]
    _ = ∫⁻ p, ∫⁻ a, Θ (C6.actR x (Matrix.of a)⁻¹ p) * f p ∂μR ∂μ := by
        refine lintegral_lintegral_swap ?_
        exact ((hΘ.comp (hact.comp ((measurable_inv_apply_of_measurable_entries.comp measurable_fst).prodMk measurable_snd))).mul
          (hf.comp measurable_snd)).aemeasurable
    _ = ∫⁻ p, f p * ∫⁻ a, Θ (C6.actR x (Matrix.of a)⁻¹ p) ∂μR ∂μ := by
        refine lintegral_congr fun p => ?_
        rw [lintegral_mul_const _ (hΘi p), mul_comm]
    _ = ∫⁻ p, f p * ∫⁻ a, Θ (C6.actR x (Matrix.of a) p) ∂μR ∂μ := by
        refine lintegral_congr fun p => ?_
        have := lintegral_inv_eq_of_mul_invariant (C6.Rset x) μR hR.ne_zero hU hRs hleft hright _ (hΘa p)
        exact congrArg (f p * ·) this
    _ = ∫⁻ p, f p ∂μ := lintegral_congr_ae (h1.mono fun p hp => by dsimp only; rw [hp, mul_one])
end GlobalTheory.ThA.QuotCut
