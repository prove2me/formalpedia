-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.top_meanAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T04:49:47.88422+00:00
-- url     : https://prove2.me/submissions/2730fea6-2b80-4c8b-a99e-40179f015aa4

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_75.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CostTwoLogBoundStatement
import Definitions.hex_95.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformAllNormHeightBoundStatement
import Definitions.hex_37.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionGoodLevelStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_c6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianCmCompLawsBound
import Theorems.hex_8a.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Plug_MeanTop_primeFactors_sub
import Theorems.hex_d6.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Plug_MeanTop_spread_nonneg
import Theorems.hex_68.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Plug_MeanTop_errX_eq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_e4.hex_e3.Thm_GlobalTheory_CompanionTheory_Relay_uniform_all_norm_height_bound
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_99.hex_fd.Thm_GlobalTheory_Published_IsGoodCMCurve_j_eq
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_Published_IsIntegersLattice_j_eq
import Theorems.hex_00.hex_00.Thm_GlobalTheory_PushInv_spread
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_67.hex_38.Thm_GlobalTheory_T_cost_two_log_bound
import Theorems.hex_46.hex_ff.Thm_GlobalTheory_T_full_intersection_good_level
import Theorems.hex_58.hex_69.Thm_GlobalTheory_T_tower_weight_of_zero
import Theorems.hex_6d.hex_d0.Thm_GlobalTheory_T_uniform_all_norm_height_bound
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_TorsionGen_spread
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_ae.hex_81.Thm_PI_FdFjNearSup_W_spread_nonneg
import Theorems.hex_0a.hex_c1.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_bad
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c7.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalChartBounds_spread_nonneg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug
open GlobalTheory.CompanionTheory.Ar.Plug.MeanTop
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.Ar.Plug
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.Pub.NefRR → Top.Given → ArithIntersectionSystemStatement → BirationalPullbackPushforwardFormula → Top.GoodTowerExistsX → Top.VolumeTheoremX → ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (h : GenFrEx Xo c) (e : Comp Xo c → Rul Xo c), CompLaws U h e → Ref.UnifAll Xo c → FnAlgClosed Xo c → (∀ p : ℕ, p.Prime → l.GoodAt p) → l.A = 1 → 1 ≤ Dw.q → 3 * Dw.q + 1 ≤ Dw.p + Dw.q → 2 ≤ Fintype.card (CMType H) → (Nat.primeFactors (2 * (discr E).natAbs) ∪ l.M'.primeFactors).card ≤ 4 * Fintype.card (CMType H) * (Dw.p + Dw.q) ^ 2 → ∀ x : ℝ, (∀ σ, GoodEmb c σ → ∀ k (τ : E →+* ℂ), ‖τ ((U σ).X k).ξ0‖ = x) → GlobalTheory.CovHt.MeanAll U x (Real.log (hostRd E) + |hostLval H|) C := by
  intro hNef hG hII hG6 hGT hVT
  obtain ⟨II, hII⟩ := hII
  obtain ⟨CT, hCT, hT⟩ := GlobalTheory.T.full_intersection_good_level hG hGT hVT
  refine ⟨CT + 120, by linarith, ?_⟩
  intro E _ _ _ _ H Dw l Xo c r U h e hLaws hUnif hFn hGood hA hq hpq hcardΨ hbad x hx
  classical
  have hqp : Dw.q < Dw.p := by omega
  have hN : 4 ≤ Dw.p + Dw.q := by omega
  have h128 : (128 : ℝ) ≤ 4 * (Fintype.card (CMType H) : ℝ) * ((Dw.p + Dw.q : ℕ) : ℝ) ^ 2 := by
    have a : (2 : ℝ) ≤ Fintype.card (CMType H) := by exact_mod_cast hcardΨ
    have b : (4 : ℝ) ≤ ((Dw.p + Dw.q : ℕ) : ℝ) := by exact_mod_cast hN
    nlinarith
  have hbadT : (2 * discr E * (l.M' : ℤ)).natAbs.primeFactors.card ≤ 4 * Fintype.card (CMType H) * (Dw.p + Dw.q) ^ 2 :=
    (Finset.card_le_card (primeFactors_sub _ _)).trans hbad
  obtain ⟨Y, T, o, κ, -, hCO, hTbad, hProp, hT1, -, hMS⟩ :=
    hT E H Dw l Xo c II hII hFn hGood hA hq hpq hbadT
  have hj : T.j = Dw.p := o.toTowerOrigin.j_eq
  have hW := GlobalTheory.T.tower_weight_of_zero E H Dw l Xo c (T.M 0 (Classical.arbitrary T.Comp))
  intro u g hgap
  obtain ⟨-, -, -, -, hl1, -, -, -, hB⟩ := hW u
  obtain ⟨hBeq, hWH⟩ := hB g
  have hWH' : Top.WeightHyp T.j (reW u) g := by rw [hj]; exact hWH hq hqp hgap
  set B := GlobalTheory.CovHt.bndB u g with hBdef
  have hB128 : (128 : ℝ) ≤ B := by
    rw [hBeq]
    unfold Top.bigB0
    have : 0 ≤ ‖reW u‖ / g := div_nonneg (norm_nonneg _) hgap.1.le
    nlinarith
  have hBpos : 0 < B := by linarith
  have hfl128 : 128 ≤ ⌊B⌋₊ := Nat.le_floor (by exact_mod_cast hB128)
  have hflt : Top.bigB0 (reW u) g < (⌊B⌋₊ : ℝ) + 1 := by rw [← hBeq]; exact Nat.lt_floor_add_one B
  have hKB : 4 * Fintype.card (CMType H) * (Dw.p + Dw.q) ^ 2 ≤ ⌊B⌋₊ := by
    refine Nat.le_floor ?_
    rw [hBeq]
    unfold Top.bigB0
    have : 0 ≤ ‖reW u‖ / g := div_nonneg (norm_nonneg _) hgap.1.le
    push_cast at h128 ⊢
    nlinarith
  have hTb : T.bad.card ≤ ⌊B⌋₊ := by rw [hTbad]; exact hbadT.trans hKB
  have hM := hMS (reW u) g hWH' ⌊B⌋₊ hfl128 hflt hTb
  have hsl := fun Z => GlobalTheory.T.uniform_all_norm_height_bound hNef hG hG6 E H Dw l Xo c r U h e hLaws hUnif x hx Y T o κ II hCO hII hProp hT1 Z u g B
    hgap.2.1 hWH' (le_of_eq hBeq.symm)
  obtain ⟨hc0, hc⟩ := GlobalTheory.T.cost_two_log_bound E H l B hB128 (hbad.trans hKB)
  refine ⟨fun Z => T.slope II ⌊B⌋₊ (κ Z) (reW u) - 2 * costTwo l B * GlobalTheory.CovHt.l1 u, hsl, ?_⟩

  have hfin : (∑ᶠ Z, (T.slope II ⌊B⌋₊ (κ Z) (reW u) - 2 * costTwo l B * GlobalTheory.CovHt.l1 u)) =
      ∑ c', (T.slope II ⌊B⌋₊ c' (reW u) - 2 * costTwo l B * GlobalTheory.CovHt.l1 u) := by
    rw [finsum_comp_equiv κ (f := fun c' => T.slope II ⌊B⌋₊ c' (reW u) - 2 * costTwo l B * GlobalTheory.CovHt.l1 u)]
    exact finsum_eq_sum_of_fintype _
  have hcard : (Nat.card (Comp Xo c) : ℝ) = Fintype.card T.Comp := by
    rw [Nat.card_congr κ, Nat.card_eq_fintype_card]
  have hn : (0 : ℝ) < Fintype.card T.Comp := by exact_mod_cast Fintype.card_pos
  rw [hfin, hcard, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hn.ne']
  set S := (∑ c', T.slope II ⌊B⌋₊ c' (reW u)) / (Fintype.card T.Comp : ℝ) with hS
  have hmin : min T.j (Dw.p + Dw.q - T.j) = Dw.q := by rw [hj]; omega
  unfold Top.RootTower.bracket at hM
  rw [hmin, ← hl1] at hM
  have hrd : 0 < hostRd E := by
    unfold hostRd
    exact Real.rpow_pos_of_pos (abs_pos.2 (by exact_mod_cast discr_ne_zero E)) _
  have hfl : (0 : ℝ) < ⌊B⌋₊ := by exact_mod_cast (show 0 < ⌊B⌋₊ by omega)
  have hlog : Top.bigLam ⌊B⌋₊ (hostRd E) (hostLval H) ≤ Real.log B + Real.log (hostRd E) + |hostLval H| := by
    unfold Top.bigLam
    rw [Real.log_mul hfl.ne' hrd.ne']
    have := Real.log_le_log hfl (Nat.floor_le hBpos.le)
    linarith
  have hsp0 := spread_nonneg (by omega) (reW u)
  have hL1 : 0 ≤ GlobalTheory.CovHt.l1 u := by
    unfold GlobalTheory.CovHt.l1
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hq0 : (0 : ℝ) ≤ (Dw.q : ℝ) := Nat.cast_nonneg _
  have a1 := mul_le_mul_of_nonneg_right hlog hL1
  have a2 : 0 ≤ |hostLval H| * GlobalTheory.CovHt.l1 u := mul_nonneg (abs_nonneg _) hL1
  have a3 : 0 ≤ (Dw.q : ℝ) * Top.spread (reW u) := mul_nonneg hq0 hsp0
  have a4 := mul_le_mul_of_nonneg_right hc hL1
  have a5 : CT * (Top.bigLam ⌊B⌋₊ (hostRd E) (hostLval H) * GlobalTheory.CovHt.l1 u + (Dw.q : ℝ) * Top.spread (reW u)) ≤
      CT * ((Real.log B + Real.log (hostRd E) + |hostLval H|) * GlobalTheory.CovHt.l1 u + (Dw.q : ℝ) * Top.spread (reW u)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCT
  have a6 : Real.log B * GlobalTheory.CovHt.l1 u + Real.log (hostRd E) * GlobalTheory.CovHt.l1 u ≤
      (Real.log B + Real.log (hostRd E)) * GlobalTheory.CovHt.l1 u := by ring_nf; rfl
  rw [errX_eq]
  nlinarith
end GlobalTheory.CompanionTheory.Ar.Plug
