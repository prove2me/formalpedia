-- Prove2me | solution 1 for GlobalTheory.Reg.UnitBall.as_le_liftable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:24:38.036048+00:00
-- url     : https://prove2.me/submissions/4c5a527b-e828-4f30-a024-1d809228abe7

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_86.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralElementsGenericLinearSectionGaussPointStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SubalgebraEqIntegralClosureOfValuesResiduesStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPointsStatement
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisationStatement
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralCongrWeakApproximationStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
import Theorems.hex_04.hex_af.Thm_GlobalTheory_Reg_UnitBall_core
import Theorems.hex_09.hex_25.Thm_GlobalTheory_Reg_UnitBall_valV_lt_of_nval_lt
import Theorems.hex_44.hex_af.Thm_GlobalTheory_Reg_UnitBall_liftable_le
import Theorems.hex_d3.hex_02.Thm_GlobalTheory_Reg_UnitBall_ratio_liftable
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_Reg_UnitBall_exists_ev_ne
import Theorems.hex_86.hex_39.Thm_GlobalTheory_Reg_UnitBall_jz_ratio
import Theorems.hex_f8.hex_8b.Thm_GlobalTheory_Reg_UnitBall_residue_at
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d5.hex_78.Thm_Formalism_L2_Pj_valV_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_f0.Thm_GlobalTheory_T_exists_ratio_forms_at_points_alt
import Theorems.hex_aa.hex_61.Thm_P2M_Formalism_L2_Pj_kp_charZero__b0fae96de452
import Theorems.hex_a9.hex_c9.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_integralClosure_dvr__404d3d4ef962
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
import Theorems.hex_aa.hex_e0.Thm_ramificationDegreeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.UnitBall
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {y : PtsG G la → E.Pt' la} (hs : ∀ ζ, SecPt ζ (y ζ))
namespace GlobalTheory.Reg.UnitBall
theorem _root_.solution (hfd : FiniteDimensional (Kp (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w)) (hred : IsReduced (OsK (xplus X E hM) la G.w))
    (hU : IsUnif (OsK (xplus X E hM) la G.w) (unifO (xplus X E hM) la G.N)) [∀ ζ : PtsG G la, IsDVRAt ζ]
    {ι : Type} (Ω : ι → Type) [∀ Z, Field (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)] (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z)
    (Zc : PtsG G la → ι) (jz : ∀ ζ, Ω (Zc ζ) →+* (hs ζ).T.Fr)
    (htr : ∀ Z, Algebra.trdeg B.KO (Ω Z) = WeightFamilies.dimY D j)
    (h1 : ∀ ζ, ∃ a, vV (hs ζ).T.V (jz ζ a) = 1)
    (h2 : ∀ ζ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), gF (Zc ζ) (X.inc u F) = 0 →
      (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F)) = 0)
    (h3 : ∀ ζ (u : WeightFamilies.Wt D j) (F F' : B.Cusp j u),
      jz ζ (gF (Zc ζ) (X.inc u F)) * (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F')) =
        jz ζ (gF (Zc ζ) (X.inc u F')) * (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F)))
    (h4 : ∀ ζ ζ', ζ ≠ ζ' → Zc ζ = Zc ζ' → ∃ (u : WeightFamilies.Wt D j) (F F' : B.Cusp j u),
      (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F')) ≠ 0 ∧ (hs ζ').ev (emb (xplus X E hM) la G.N (X.inc u F')) ≠ 0 ∧
      nval (hs ζ).T.V 1 ((hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F'))) <
        nval (hs ζ).T.V 1 ((hs ζ).ev (emb (xplus X E hM) la G.N (X.inc u F))) ∧
      nval (hs ζ').T.V 1 ((hs ζ').ev (emb (xplus X E hM) la G.N (X.inc u F'))) <
        nval (hs ζ').T.V 1 ((hs ζ').ev (emb (xplus X E hM) la G.N (X.inc u F)) - (hs ζ').ev (emb (xplus X E hM) la G.N (X.inc u F'))))
    (hB : ∀ Z, CurveLoc.BirAt (xplus X E hM) G.N G.w (gF Z))
    (hC : ∀ Z (u : WeightFamilies.Wt D j) (F : B.Cusp j u), ∃ F' : B.Cusp j u, gF Z (X.inc u F') = gF Z (X.inc u F) ∧
      ∀ Z', Z' ≠ Z → gF Z' (X.inc u F') = 0) :
    As (Op (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w) ≤ liftable hs hU := by
  haveI := kp_charZero' (la := la) (G := G)
  haveI hfin : Module.Finite (Op (xplus X E hM) la G.N) ↥(As (Op (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w)) :=
    (integralClosure_dvr' (Op (xplus X E hM) la G.N) (Kp (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w)).1
  haveI : Finite (PtsG G la) :=
    (_root_.ramificationDegreeSum (Op (xplus X E hM) la G.N) (Kp (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w) (unifO (xplus X E hM) la G.N) hU.irreducible hfin).1
  refine core hU (liftable hs hU) (liftable_le hs hU) Zc (fun ζ => valV (hs ζ).T.V) (fun ζ => phiPt (hs ζ)) jz
    (fun ζ x => ord_cases (ord_phiPt (hs ζ) x)) (fun a ha => ?_) (fun ζ => ?_) (fun ζ ζ' hne hZ => ?_) (fun ζ => ?_)
  · obtain ⟨k, F, F', hF⟩ := GlobalTheory.T.exists_ratio_forms_at_points_alt D B P j (xplus X E hM) la G.N wL G.w (PtsG G la) (fun ζ => (hs ζ).T.Fr)
      (fun ζ => (hs ζ).ev) ι Ω gF Zc jz (fun ζ => exists_ev_ne (hs ζ)) h2 h3 hB hC a
    exact ratio_liftable hs hfd hU k F F' _ ha hF
  · obtain ⟨a, ha⟩ := h1 ζ
    have h0 : jz ζ a ≠ 0 := fun e => by rw [e] at ha; simp [vV] at ha
    refine ⟨a⁻¹, ?_⟩
    show valV _ _ = _
    rw [map_inv₀, map_inv₀, ← WithZero.exp_log (valV_ne_zero (V := (hs ζ).T.V) h0), ← WithZero.exp_neg]
    exact congrArg _ ha
  · obtain ⟨u, F, F', a1, a2, a3, a4⟩ := h4 ζ ζ' hne hZ
    refine ⟨fun Z => gF Z (X.inc u F) / gF Z (X.inc u F'), ?_, ?_⟩
    · show valV _ (jz ζ (_ / _)) < 1
      rw [jz_ratio (hs ζ) (gF _) (jz ζ) (h2 ζ) (h3 ζ) F F' a1]
      exact valV_lt_of_nval_lt a1 a3
    · show valV _ (jz ζ' (_ / _)) = 1
      rw [jz_ratio (hs ζ') (gF _) (jz ζ') (h2 ζ') (h3 ζ') F F' a2]
      have h5 := valV_lt_of_nval_lt a2 a4
      rw [sub_div, div_self a2] at h5
      rw [← add_sub_cancel 1 (_ / _)]
      exact Valuation.map_one_add_of_lt _ h5
  · refine ⟨Set.range fun q => phiPt (hs ζ) (algebraMap (Op (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w) (Tv (xplus X E hM) la G.N q)), ?_,
      fun b hb => residue_at (hs ζ) (gF _) (jz ζ) (h2 ζ) (h3 ζ) hU (htr _) _ (fun _ => rfl) b hb⟩
    rintro _ ⟨q, rfl⟩
    exact ⟨_, (liftable hs hU).algebraMap_mem _, rfl⟩
end GlobalTheory.Reg.UnitBall
