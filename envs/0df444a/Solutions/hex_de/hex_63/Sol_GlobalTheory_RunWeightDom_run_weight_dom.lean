-- Prove2me | solution 1 for GlobalTheory.RunWeightDom.run_weight_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:48:18.195516+00:00
-- url     : https://prove2.me/submissions/11b3439a-a850-4ad9-9137-632ee881d47a

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ComponentModelWeightDimensionDictionary
import Definitions.hex_1b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaWeightData
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunWeightDom
import Theorems.hex_07.hex_f8.Thm_GlobalTheory_RunWeightDom_block
import Theorems.hex_f8.hex_0a.Thm_GlobalTheory_RunWeightDom_row
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ae.hex_a5.Thm_GlobalTheory_Shares_WtDic_weights_dictionary
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_e0.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_RgD_block
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open GlobalTheory GlobalTheory.RunWeightDom
namespace GlobalTheory.RunWeightDom
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CR CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ), FamilyHypotheses.HypPage large₂ (recPJ h j hj) H C2 A2 CR CT ka wL wF Tn nP nW h0 → j < D.R.m → 8 ≤ D.R.r → ∀ k : (T.U j T.σ₀).Comp, IsStrictDom ((T.U j T.σ₀).X k) (laR T j wL k) ∧ IsStrictDom ((T.U j T.σ₀).X k) (2 • laR T j wL k - de2W ((T.U j T.σ₀).X k)) ∧ ∀ τ : ((T.U j T.σ₀).X k).Ψ, (∀ a b : Fin D.R.r, (b : ℕ) = a + 1 → (b : ℕ) ≠ ((T.U j T.σ₀).X k).p0 → (laR T j wF k - kapW ((T.U j T.σ₀).X k) - WeightFamilies.dimY D j • laR T j wL k) τ b + 2 * (laR T j wL k τ a - laR T j wL k τ b) ≤ (laR T j wF k - kapW ((T.U j T.σ₀).X k) - WeightFamilies.dimY D j • laR T j wL k) τ a) ∧ ∀ a b : Fin D.R.r, (a : ℕ) < ((T.U j T.σ₀).X k).p0 → ((T.U j T.σ₀).X k).p0 ≤ (b : ℕ) → 19 * (Tn : ℤ) ≤ 10 * (laR T j wL k τ b - laR T j wL k τ a) ∧ 2 * (laR T j wL k τ ⟨D.R.r - 1, by have := a.2; omega⟩ - laR T j wL k τ ⟨0, by have := a.2; omega⟩) ≤ (laR T j wF k - kapW ((T.U j T.σ₀).X k) - WeightFamilies.dimY D j • laR T j wL k) τ ⟨D.R.r - 1, by have := a.2; omega⟩ - (laR T j wF k - kapW ((T.U j T.σ₀).X k) - WeightFamilies.dimY D j • laR T j wL k) τ ⟨0, by have := a.2; omega⟩ := by
  intro D T h j hj large₂ H C2 A2 CR CT ka wL wF Tn nP nW h0 hH hjm hr k
  have hj' : 1 ≤ j ∧ j ≤ D.R.m := hj
  obtain ⟨-, -, -, -, -, hp0, -, tt, hlaR⟩ := GlobalTheory.Shares.WtDic.weights_dictionary D T h j hj k
  unfold FamilyHypotheses.HypPage at hH
  obtain ⟨-, hS, -⟩ := hH
  unfold SetC at hS
  obtain ⟨-, hgP, hgM, hh0, -, hlP, hlM, -, -, -, -, -, -, -, hIsL, hIsF, -, -, -, h40, hc, -⟩ := hS
  unfold IsL at hIsL
  unfold IsF' at hIsF
  obtain ⟨hwLn, hLP, hLM⟩ := hIsL
  obtain ⟨-, hFP, hFM⟩ := hIsF
  have hsum : (D.R.sigW j).1 + (D.R.sigW j).2 = D.R.r := Formalism.L2.Geo.sigW_sum D hj'.1 hj'.2
  have hk := D.R.m_add_three_le_k
  have hq : 0 < (D.R.sigW j).2 := by
    show 0 < D.R.m - j
    omega
  have hp : 0 < (D.R.sigW j).1 := by
    show 0 < D.R.k + j - 1
    omega
  have hTp : ((Tp D j Tn : ℕ) : ℤ) = (Tn : ℤ) + (WeightFamilies.dimY D j : ℤ) + 2 := by
    unfold Tp
    push_cast
    ring
  have hD : (0 : ℤ) ≤ (WeightFamilies.dimY D j : ℤ) := by positivity
  have hr0 : (0 : ℤ) ≤ (D.R.r : ℤ) := by positivity
  have h40' : 40 * ((WeightFamilies.dimY D j : ℤ) + 2) ≤ (Tn : ℤ) := by exact_mod_cast h40
  have hc' : ((WeightFamilies.dimY D j : ℤ) + 2) * (nW : ℤ) + 2 * (D.R.r : ℤ) ≤ (Tn : ℤ) := by exact_mod_cast hc
  have hwn : ((wL.n / 2 : ℕ) : ℤ) * 2 = (nW : ℤ) := by
    rw [← hwLn]
    exact_mod_cast Nat.div_two_mul_two_of_even wL.n_even
  have gP : ∀ (t : D.what₂.Tau) (i : Fin (D.R.sigW j).1), i.1 + 1 < (D.R.sigW j).1 →
      ((Tn : ℤ) + (WeightFamilies.dimY D j : ℤ) + 2) * ((Tn : ℤ) + (WeightFamilies.dimY D j : ℤ) + 2 + 2 * (D.R.r : ℤ)) ≤
        gapZ (ka.aP t) i + 2 := by
    intro t i hi
    have h1 := hgP t i hi
    push_cast at h1
    rw [hTp] at h1
    exact h1
  have gM : ∀ (t : D.what₂.Tau) (i : Fin (D.R.sigW j).2), i.1 + 1 < (D.R.sigW j).2 →
      ((Tn : ℤ) + (WeightFamilies.dimY D j : ℤ) + 2) * ((Tn : ℤ) + (WeightFamilies.dimY D j : ℤ) + 2 + 2 * (D.R.r : ℤ)) ≤
        gapZ (ka.aM t) i + 2 := by
    intro t i hi
    have h1 := hgM t i hi
    push_cast at h1
    rw [hTp] at h1
    exact h1
  have lP : ∀ (t : D.what₂.Tau) (i : Fin (D.R.sigW j).1), i.1 + 1 = (D.R.sigW j).1 →
      2 * (Tn : ℤ) ^ 2 ≤ (ka.aP t i : ℤ) := by
    intro t i hi
    have h1 := hlP t i hi
    have h2 : 2 * (Tn : ℝ) ^ 2 ≤ (ka.aP t i : ℝ) := by linarith
    exact_mod_cast h2
  have lM : ∀ (t : D.what₂.Tau) (i : Fin (D.R.sigW j).2), i.1 + 1 = (D.R.sigW j).2 →
      2 * (Tn : ℤ) ^ 2 ≤ (ka.aM t i : ℤ) := by
    intro t i hi
    have h1 := hlM t i hi
    have h2 : 2 * (Tn : ℝ) ^ 2 ≤ (ka.aM t i : ℝ) := by linarith
    exact_mod_cast h2
  have LPf : ∀ (t : D.what₂.Tau) (i : Fin (D.R.sigW j).1), gapZ (wL.aP t) i =
      if i.1 + 1 < (D.R.sigW j).1 then Int.fdiv (gapZ (ka.aP t) i + 2) ((Tn : ℤ) + (WeightFamilies.dimY D j : ℤ) + 2)
      else Int.fdiv ((ka.aP t i : ℤ) - (((WeightFamilies.dimY D j : ℤ) + 2) * (nW : ℤ) + 2 * (D.R.r : ℤ)))
        ((Tn : ℤ) + (WeightFamilies.dimY D j : ℤ) + 2) := by
    intro t i
    rw [hLP t i, hTp, sub_sub]
  have LMf : ∀ (t : D.what₂.Tau) (i : Fin (D.R.sigW j).2), gapZ (wL.aM t) i =
      if i.1 + 1 < (D.R.sigW j).2 then Int.fdiv (gapZ (ka.aM t) i + 2) ((Tn : ℤ) + (WeightFamilies.dimY D j : ℤ) + 2)
      else Int.fdiv ((ka.aM t i : ℤ) - 0) ((Tn : ℤ) + (WeightFamilies.dimY D j : ℤ) + 2) := by
    intro t i
    rw [hLM t i, hTp, sub_zero]
  have BP := fun t : D.what₂.Tau => block hp (ka.aP t) (wL.aP t) (wF.aP t) (Tn : ℤ) (WeightFamilies.dimY D j : ℤ)
    (D.R.r : ℤ) (((WeightFamilies.dimY D j : ℤ) + 2) * (nW : ℤ) + 2 * (D.R.r : ℤ)) hD hr0 h40' hc' (gP t) (lP t)
    (LPf t) (hFP t)
  have BM := fun t : D.what₂.Tau => block hq (ka.aM t) (wL.aM t) (wF.aM t) (Tn : ℤ) (WeightFamilies.dimY D j : ℤ)
    (D.R.r : ℤ) 0 hD hr0 h40' (by positivity) (gM t) (lM t) (LMf t) (hFM t)
  have RW := fun τ : ((T.U j T.σ₀).X k).Ψ =>
    row (r := D.R.r) (p := (D.R.sigW j).1) (q := (D.R.sigW j).2) hsum (Tn : ℤ) (WeightFamilies.dimY D j : ℤ)
      ((wL.n / 2 : ℕ) : ℤ) ((wF.n / 2 : ℕ) : ℤ) (by positivity) (by positivity)
      (fun i => (ext0 (wL.aP (tt τ)) i : ℤ)) (fun i => (ext0 (wL.aM (tt τ)) i : ℤ))
      (fun i => (ext0 (wF.aP (tt τ)) i : ℤ)) (fun i => (ext0 (wF.aM (tt τ)) i : ℤ))
      (laR T j wL k τ) (laR T j wF k τ) (by positivity)
      (fun a => by rw [hlaR wL τ a, hp0]) (fun a => by rw [hlaR wF τ a, hp0])
      (BP (tt τ)).1 (BP (tt τ)).2.1 (BP (tt τ)).2.2.1
      (by
        have h1 := (BP (tt τ)).2.2.2
        rw [← hwn] at h1
        linarith)
      (BM (tt τ)).1 (BM (tt τ)).2.1 (BM (tt τ)).2.2.1 (BM (tt τ)).2.2.2
  unfold IsStrictDom de2W kapW
  rw [hp0]
  refine ⟨fun τ => ?_, fun τ => ?_, fun τ => ?_⟩
  · obtain ⟨R1, R2, -, R4, -⟩ := RW τ
    refine ⟨R1, R2, fun i j hi hj => ?_⟩
    linarith [R4 i j hi hj]
  · obtain ⟨R1, R2, -, R4, -⟩ := RW τ
    simp only [Pi.sub_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    refine ⟨fun i j hij hjq => ?_, fun i j hqi hij => ?_, fun i j hi hj => ?_⟩
    · have hij' : (i : ℕ) < j := hij
      have h1 := R1 i j hij hjq
      split_ifs <;> omega
    · have hij' : (i : ℕ) < j := hij
      have h1 := R2 i j hqi hij
      split_ifs <;> omega
    · have h1 := R4 i j hi hj
      split_ifs <;> omega
  · obtain ⟨-, -, R3, R4, R5⟩ := RW τ
    refine ⟨fun a b hb hbq => ?_, fun a b ha hb => ⟨R4 a b ha hb, ?_⟩⟩
    · have h1 := R3 a b hb hbq
      simp only [Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      linarith
    · have h1 := R5 ⟨0, by omega⟩ ⟨D.R.r - 1, by omega⟩ rfl rfl hp hq
      simp only [Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      linarith
end GlobalTheory.RunWeightDom
