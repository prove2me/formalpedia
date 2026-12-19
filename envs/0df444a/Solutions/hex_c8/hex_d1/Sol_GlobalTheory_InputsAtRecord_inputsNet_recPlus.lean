-- Prove2me | solution 1 for GlobalTheory.InputsAtRecord.inputsNet_recPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:00:47.276372+00:00
-- url     : https://prove2.me/submissions/4d97a66d-def3-443f-b294-51d2dbb3f1cf

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharactersStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CombinedBoundForRunScalarsStatement
import Definitions.hex_ae.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsScalarWeightAuxiliaryFormOfRunConditionsStatement
import Definitions.hex_26.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdmissibleThetaLatticeGeneratorsStatement
import Definitions.hex_00.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunHypothesesFormsScalarsOfParameterConditionsStatement
import Definitions.hex_c6.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralFormsLogSupNormLowerBoundAbsoluteStatement
import Definitions.hex_10.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaNetDimensionAndPointCountBound
import Definitions.hex_38.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageBoundPolynomialDomination
import Definitions.hex_dc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPrimeDataCurveLiftingHeightBoundsStatement
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RecursivePageLatticeBoundStatement
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesIndefiniteLiftIndexStatement
import Definitions.hex_a9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesDefiniteLiftIndexStatement
import Definitions.hex_27.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIndexBoundHypothesesWithNetAllValuedPoints
import Theorems.hex_34.hex_a4.Thm_GlobalTheory_InputsAtRecord_baseIn_xplus
import Theorems.hex_22.hex_c7.Thm_GlobalTheory_InputsAtRecord_famIn_xplus
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_InputsAtRecord_tiedW_mono_count
import Theorems.hex_19.hex_a1.Thm_GlobalTheory_InputsAtRecord_genOK_refill
import Theorems.hex_fb.hex_02.Thm_GlobalTheory_InputsAtRecord_tiedEt_of_etaOK
import Theorems.hex_b1.hex_3c.Thm_GlobalTheory_InputsAtRecord_exists_gen_eta
import Theorems.hex_f9.hex_b1.Thm_GlobalTheory_InputsAtRecord_sharesAt_all
import Theorems.hex_e7.hex_f1.Thm_Formalism_L2_Pj_combBound_xplus
import Theorems.hex_b2.hex_bd.Thm_Formalism_L2_Pj_regularity_R2_extended_points
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a1.hex_1f.Thm_GlobalTheory_PowUnif_alg
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_de.hex_f8.Thm_GlobalTheory_RunJoin_growthConstantBound_gcR
import Theorems.hex_1c.hex_cf.Thm_GlobalTheory_RunJoin_net_at_run
import Theorems.hex_42.hex_5c.Thm_GlobalTheory_RunNum_polyDom_of_pageOK
import Theorems.hex_3a.hex_24.Thm_GlobalTheory_T_combinedBound_for_runScalars
import Theorems.hex_dc.hex_42.Thm_GlobalTheory_T_exists_primeData_curve_lifting_heightBounds
import Theorems.hex_f4.hex_24.Thm_GlobalTheory_T_hodgeTate_inclusion_chart_characters
import Theorems.hex_27.hex_5f.Thm_GlobalTheory_T_integralForms_logSupNorm_lower_bound_absolute
import Theorems.hex_e2.hex_be.Thm_GlobalTheory_T_recursive_page_lattice_bound
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_T_runHypotheses_formsScalars_of_parameterConditions
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.InputsAtRecord
namespace GlobalTheory.InputsAtRecord
theorem _root_.solution : ∃ (CL : ℝ) (Cq Z₀ : ℝ → ℝ → ℝ), ∀ (D : D7) (T : Top D) (h : LawsP T) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ), ParOK T EX p j → PageOK large₂ (recPJ h j hj) H C2 A2 CT ka wL wF Tn nP nW h0 → Z₀ H.CA H.CK ≤ zBase large₂ → InputsNet large₂ (recPlus h j hj) (kR CL) H 1 4 (Cq H.CA H.CK) 4 C2 A2 7 CT (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) ka wL wF Tn nP nW h0 (nusR h j wL) ∧ PageSupp D large₂ (recB h.toLawsCore) C2 A2 nW (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) wL := by
  obtain ⟨CL, hCL, hLam⟩ := GlobalTheory.T.integralForms_logSupNorm_lower_bound_absolute
  obtain ⟨Cq, hQ⟩ := GlobalTheory.T.recursive_page_lattice_bound
  obtain ⟨Z₀, hZ⟩ := GlobalTheory.RunNum.polyDom_of_pageOK CL Cq hCL
  refine ⟨CL, Cq, Z₀, ?_⟩
  intro D T h hinj EX p j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hPar hP hZ0
  obtain ⟨hH, hLat, -, hSupp, Sh, hSh, hTh⟩ :=
    GlobalTheory.T.runHypotheses_formsScalars_of_parameterConditions D T h hinj EX p j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hPar hP
  refine ⟨?_, hSupp⟩
  obtain ⟨G₁, hG₁, hE₁⟩ := exists_gen_eta D T h hinj EX p j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hPar.orient hP
  obtain ⟨del, th', hth', hsh⟩ := sharesAt_all D T h j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 EX p _ _ hPar hP hH hLat
    G₁ hG₁ hE₁ _ hSh
  obtain ⟨hBas, hRd, hRho, hRhoP, hCont⟩ := hsh G₁.rz G₁.alz G₁.th0 G₁.zc G₁.rq G₁.th G₁.iet G₁.et
  have hG := genOK_refill h j hj large₂ G₁ _ _ hG₁ del th' G₁.rz G₁.alz G₁.th0 G₁.zc G₁.rq G₁.th G₁.iet G₁.et
  generalize hGdef : FamilyHypotheses.refill G₁ del th' G₁.rz G₁.alz G₁.th0 G₁.zc G₁.rq G₁.th G₁.iet G₁.et = G at hBas hRho hCont hG
  have hE : j < D.R.m → EtaOK h j hj large₂ wL G.iet G.et := by subst hGdef; exact hE₁
  have hTh' := hTh G (by subst hGdef; exact hth')
  have hdel : G.del = del := by subst hGdef; rfl
  rw [← hdel] at hRd
  obtain ⟨hComb, hc⟩ := GlobalTheory.T.combinedBound_for_runScalars GlobalTheory.T.hodgeTate_inclusion_chart_characters D T h hinj EX p j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hPar.orient hP G hE
  obtain ⟨Nt, σ₀, hMax, hSup, hPG, hInj, hCard, hSub, -, hlog⟩ :=
    GlobalTheory.RunJoin.net_at_run D T h j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hP
  have hLam' := hLam D T h large₂ H.CA hP.hyp.1 j
  have hQf := GlobalTheory.T.exists_primeData_curve_lifting_heightBounds D T h j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 _ _ CL hPar.alg hP hH hCL hLam' G hG hE hTh' hBas
    (hlog G.del hLat hRd) hComb
  obtain ⟨hGq, hPoly⟩ := hZ D _ _ j (recPJ h j hj) large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hj hP hZ0
  have hBase : BaseIn large₂ (recPJ h j hj) (kR CL) H 1 4 (Cq H.CA H.CK) 4 C2 A2 7 CT
      (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) ka wL wF Tn nP nW h0 (nusR h j wL) :=
    ⟨hH, hLat, hLam' ka, fun hlt => hQ D T h j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hP hlt hLat, hSub⟩
  have hFam : FamIn large₂ (kR CL) H 1 4 (Cq H.CA H.CK) 4 C2 A2 7 (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) Tn G
      (gcR large₂ (recB h.toLawsCore)) (phR large₂ (recB h.toLawsCore) CL wL) (prwR large₂) (WeightFamilies.PPv D large₂ 200000 2) (pdR large₂ ka) :=
    ⟨tiedW_mono_count (by unfold prwR; linarith) hG.1, hTh', tiedEt_of_etaOK h j hj large₂ G hE, le_rfl, growthConstantBound_gcR large₂ _, hGq,
      hRd, hRho, hRhoP, hPoly, hBas, hCont⟩
  have hComb' := combBound_xplus (recPJ h j hj) (extAll h j hj) (intAtExt_extAll h j hj)
    (fun {wL} {n} gens => NoCommonZero (T.Q.Xo j) T.Q.c fun i => (gens i).1)
    G _ _ hc.le _ hG.1.1 hG.2.2.2.1 (fun la _ ha => Formalism.L2.Pj.vAdd_int_nonneg la ha) hComb (regularity_R2_extended_points h j hj)
  exact ⟨baseIn_xplus (extAll h j hj) (intAtExt_extAll h j hj) hBase,
    gd2Xplus G (extAll h j hj) (intAtExt_extAll h j hj), _, _, _, _, _, ⟨Nt, σ₀, hMax, hSup, hPG, hInj, hCard⟩,
    famIn_xplus (extAll h j hj) (intAtExt_extAll h j hj) hFam, hComb', hQf⟩
end GlobalTheory.InputsAtRecord
