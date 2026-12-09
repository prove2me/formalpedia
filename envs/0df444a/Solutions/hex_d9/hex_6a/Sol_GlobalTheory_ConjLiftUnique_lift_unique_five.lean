-- Prove2me | solution 1 for GlobalTheory.ConjLiftUnique.lift_unique_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:42:42.002085+00:00
-- url     : https://prove2.me/submissions/244fa497-6b1c-40ee-bfe2-4e9a3ce58e6e

import Mathlib
import Definitions.hex_c8.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfCore
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_09.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMapNormEquivariantBasisOfFive
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftEquivarianceWeilModel
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelsEvaluateFirst
import Definitions.hex_1e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelsEvaluateSecond
import Definitions.hex_a6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaValuesCoefficientExists
import Definitions.hex_ea.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftUniqueUpToUnit
import Definitions.hex_5c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLiftUniqueAndBaseDatum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0a.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqGlue_theta
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_69.hex_d7.Thm_GlobalTheory_Chain_VacVec_cart_isCartanInv
import Theorems.hex_e8.hex_33.Thm_GlobalTheory_ClsVal_exists_isometry
import Theorems.hex_34.hex_e2.Thm_GlobalTheory_ConjLiftUnique_exists_isometry
import Theorems.hex_30.hex_f1.Thm_GlobalTheory_ConjLiftUnique_io_unique
import Theorems.hex_d6.hex_4f.Thm_GlobalTheory_ConjLiftUnique_thetaP_eq
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_ConjLiftUnique_vec_unique
import Theorems.hex_3b.hex_ad.Thm_GlobalTheory_DatumFock_isFockVacAt_thPVec
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_9f.hex_cd.Thm_GlobalTheory_FockBasis_isCartanInv_one
import Theorems.hex_ef.hex_26.Thm_GlobalTheory_FockCompactAction_isCartanInv_one
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_8c.hex_12.Thm_GlobalTheory_GalLift_ProjLift_holShape_of_overK
import Theorems.hex_64.hex_1a.Thm_GlobalTheory_GalLift_Vec_isCartanInv_one
import Theorems.hex_21.hex_2f.Thm_GlobalTheory_GalLift_Vec_theta_of_thetaAt
import Theorems.hex_a3.hex_e5.Thm_GlobalTheory_GalLift_rescale_inj
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_29.hex_0e.Thm_GlobalTheory_HolLowOnce_lowSm_and_lowIrr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_73.hex_67.Thm_GlobalTheory_OneMapRef_FrameConst_isCartanInv_one
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_15.hex_62.Thm_GlobalTheory_PhaseRationalDegenerate_IsRat_act
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_44.hex_ba.Thm_GlobalTheory_SDFrameLattice_isSelfDualC_of_isSDFrame
import Theorems.hex_b0.hex_8f.Thm_GlobalTheory_SW_EisBdd_pair
import Theorems.hex_0b.hex_79.Thm_GlobalTheory_SW_HermLat_indep
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_SW_RecSum_Near_inf
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_34.hex_a0.Thm_GlobalTheory_SelfDualClasses_exists_isometry
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_52.hex_fc.Thm_GlobalTheory_ThetaRho_exists_isometry
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_UnifPoint_exists_isometry
import Theorems.hex_30.hex_07.Thm_GlobalTheory_UnitarySmVec_SmFam_vec
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_UnitarySwap_SelfDual_pair
import Theorems.hex_4e.hex_7e.Thm_GlobalTheory_WeilUniq_weilDatum_unique
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_fe.hex_de.Thm_ReciprocityTheory_L2DbarEstimates_E_pair
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjLiftUnique
set_option maxHeartbeats 1600000
namespace GlobalTheory.ConjLiftUnique
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Core5 R F → ∀ (i : Fin D.R.m), ∀ gramR c0R c0L, Comparison₂ R gramR c0R c0L → ∀ (σ : D.what₂.LL →+* ℂ), OverK σ → ∀ (μ' η' : (AE D)ˣ →* Circle) (c : CoefA (Vc D i)) (c₁ : VsV D i D.what₂.LL →ₛₗ[σ] c.W) (H : HMod (Bridge.Gf (Vc D i) → c.W)) (j : A.fam.amb.FL i A.μ0 →ₛₗ[σ] H.H) (c' : CoefA (Vc D i)) (c₁' : VsV D i D.what₂.LL →ₛₗ[σ] c'.W) (H' : HMod (Bridge.Gf (Vc D i) → c'.W)) (j' : A.fam.amb.FL i A.μ0 →ₛₗ[σ] H'.H), IsConjForms R i σ (c0L i) c c₁ H j → IsConjForms R i σ (c0L i) c' c₁' H' j' → ∀ (ω : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (WO (Vc D i) (Wc D i) → ℂ)) (f₀ f : WO (Vc D i) (Wc D i) → ℂ) (B : D.what₂.Tau → Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) ℂ) (io : LowT (R.MW i σ) →ₗ[ℂ] c.W →ₗ[ℂ] PolF D (Wc D i).rank (Vc D i).rank) (thP : LinearMap.range (c.ext ∘ₗ H.e) →ₗ[ℂ] (LowT (R.MW i σ) →ₗ[ℂ] (GA D (Wc D i) → ℂ))) (ω' : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (WO (Vc D i) (Wc D i) → ℂ)) (f₀' f' : WO (Vc D i) (Wc D i) → ℂ) (B' : D.what₂.Tau → Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) ℂ) (io' : LowT (R.MW i σ) →ₗ[ℂ] c'.W →ₗ[ℂ] PolF D (Wc D i).rank (Vc D i).rank) (thP' : LinearMap.range (c'.ext ∘ₗ H'.e) →ₗ[ℂ] (LowT (R.MW i σ) →ₗ[ℂ] (GA D (Wc D i) → ℂ))), LiftData R i σ μ' η' c H ω f₀ f B io thP → LiftData R i σ μ' η' c' H' ω' f₀' f' B' io' thP' → ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ x v, thP' ((c'.ext ∘ₗ H'.e).rangeRestrict (j' x)) v = κ • thP ((c.ext ∘ₗ H.e).rangeRestrict (j x)) v := by
  intro D G _ _ Pl0 T0 A Ks _ _ _ R F hC i gramR c0R c0L hT σ hσ μ' η' c c₁ H j c' c₁' H' j' hj hj' ω f₀ f B io thP ω' f₀' f'
    B' io' thP' hL hL'
  have hθ : IsInfFam R.θ := hC.models.inf
  have hlow := GlobalTheory.HolLowOnce.lowSm_and_lowIrr D _ _ _ (GlobalTheory.GalLift.ProjLift.holShape_of_overK R i hσ)
  have sdV := GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hC.lev.βV i)
  have sdW := GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hC.lev.βW i)
  have hc := GlobalTheory.Chain.VacVec.cart_isCartanInv (R.MW i σ)
  have hV := fun τ => GlobalTheory.GalLift.Vec.isCartanInv_one (hC.models.BV i τ)
  have h1 := vec_unique (D.sp.V_sig _) (D.sp.W_sig _) hV hc sdV sdW hL.2.1.vec hL'.2.1.vec
  obtain ⟨a, ha, rfl⟩ := h1
  have h2 := exists_isometry (bVV D.what₂.LL (lamV D i)) hj.coef hj'.coef c₁ c₁' hj.indep hj.span hj'.indep hj'.span
    (fun a b => (hj'.pair a b).trans (hj.pair a b).symm) (fun γ hγ => by
      have hγ' := hγ
      unfold GQ HFinIn at hγ'
      obtain ⟨g, -, hg⟩ := hγ'
      exact ⟨_, hj.act ⟨γ, hγ⟩ g hg.symm, hj'.act ⟨γ, hγ⟩ g hg.symm⟩)
  obtain ⟨Φ, p1, p2, p3⟩ := h2
  have hv := hL.2.1.vec
  have hv2 := hv.2
  obtain ⟨e, -, h5⟩ := hv2
  have hf := GlobalTheory.GalLift.Vec.theta_of_thetaAt hL.1.std hθ h5 hv.1.2.theta
  have h3 := io_unique hL.1 hL'.1 hθ (D.sp.V_sig _) (D.sp.W_sig _) hV hlow.1 hlow.2 hj.coef Φ p2 p3 hf
    (GlobalTheory.DatumFock.isFockVacAt_thPVec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hf) ha hL.2.1.onb hL'.2.1.onb hL.2.2.1 hL'.2.2.1
  obtain ⟨κ, hκ, hk⟩ := h3
  have hinj := rescale_inj (bVV D.what₂.LL (lamV D i)) D.what₂.embLL (c0L i) (hT.mapL i).2.1
  have hb : ∀ x h, H'.e (j' x) h = Φ (H.e (j x) h) := fun x h => by
    have b1 := hj.base x h
    have b2 := hj'.base x h
    obtain ⟨v, q1, q2⟩ := b1
    obtain ⟨v', q1', q2'⟩ := b2
    have q3 : v = v' := hinj (q1.symm.trans q1')
    exact q2'.trans ((congrArg c₁' q3.symm).trans ((p1 v).symm.trans (congrArg Φ q2.symm)))
  exact ⟨κ, hκ, fun x v => thetaP_eq (fun p y => (GlobalTheory.WeilUniq.weilDatum_unique D R.ψ hL.1.std _ _ _ _ ω ω' hL.1 hL'.1 p _
    (hL'.2.1.theta y)).symm) Φ hk hL.2.2.2 hL'.2.2.2 _ _
    (fun h => (congrArg (c'.ρ h⁻¹) (hb x _)).trans (p3 _ _).symm) v⟩
end GlobalTheory.ConjLiftUnique
