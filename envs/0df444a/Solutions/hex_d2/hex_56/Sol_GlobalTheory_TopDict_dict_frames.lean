-- Prove2me | solution 1 for GlobalTheory.TopDict.dict_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T02:30:00.20593+00:00
-- url     : https://prove2.me/submissions/b8fe42b6-3dc4-485b-aaa3-7b9c3718e7f8

import Mathlib
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RegConst
import Definitions.hex_17.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FstIsFinFFrames
import Definitions.hex_87.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinFSndFrames
import Definitions.hex_dc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorMaximalCompactMovedBases
import Definitions.hex_25.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFramesDoublingPolynomialExists
import Theorems.hex_8c.hex_29.Thm_GlobalTheory_TopDict_exists_change
import Theorems.hex_05.hex_d5.Thm_GlobalTheory_TopDict_isEigB_of_onb
import Theorems.hex_ba.hex_17.Thm_GlobalTheory_TopDict_isEigB_fr
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_TopDict_cart_frSgn_true
import Theorems.hex_dc.hex_68.Thm_GlobalTheory_TopDict_cart_frSgn_false
import Theorems.hex_eb.hex_a2.Thm_GlobalTheory_TopDict_isCartanInv_neg
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_d4.hex_fd.Thm_Formalism_FourierDecayAlt_P_WittOrthonormalBasis_onb
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_b1.hex_49.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_neg
import Theorems.hex_b2.hex_97.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_neg
import Theorems.hex_d7.hex_67.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_neg
import Theorems.hex_69.hex_e6.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_neg
import Theorems.hex_e7.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_neg
import Theorems.hex_20.hex_30.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_neg
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_73.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_neg
import Theorems.hex_85.hex_77.Thm_Formalism_MainNotions_G_Joints_HomD_neg
import Theorems.hex_0b.hex_ec.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_neg
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ChiGrid_isCartanInv_neg
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_DefLift_AllPlus_cart
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_f3.hex_37.Thm_GlobalTheory_LatticeStabLocal_IsComb_neg
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_bd.hex_e3.Thm_GlobalTheory_StageDict_fst_isFinF_frames
import Theorems.hex_bd.hex_5a.Thm_GlobalTheory_StageDict_isFinF_snd_frames
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_f3.hex_a4.Thm_GlobalTheory_VolHeckeCompare_exists_change
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_d0.hex_e6.Thm_PI_TermsAtPtFiniteW_IntE_neg
import Theorems.hex_cc.hex_f0.Thm_PI_WADVR_Sm_neg
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.ConstRatio (Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.TopDict
open Matrix
namespace GlobalTheory.TopDict
theorem _root_.solution {D : D7} {T : Type} {A A' WW : HSp D} (X : Tri T A A' WW) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
    (α β : T → ((AE D)ˣ →* Circle)) (νH : T → Formalism.L2.Host.HChar D.host.E) (S : T → Finset (HeightOneSpectrum (𝓞 D.host.E)))
    (hX : X.Is ψ θ α β νH S) (FA : Fr A) (FA' : Fr A') (FW : Fr WW) (hA : X.rA.s = FA.cart) (hA' : X.rA'.s = FA'.cart)
    (hW : X.rW.s = FW.cart) :
    ∃ (σ : PolF D WW.rank A.rank ≃ₗ[ℂ] PolF D WW.rank A.rank) (σ' : PolF D WW.rank A'.rank ≃ₗ[ℂ] PolF D WW.rank A'.rank), ∀ t : T,
      IsFinF ψ θ true FA FW (X.f t) ∧ IsFinF ψ θ false FA' FW (X.f' t) ∧
      (∀ P g h, X.ker ψ θ t P h g = thetaKO (X.ω t) g h (fockF ψ θ true FA FW (X.f t) (σ P))) ∧
      ∀ P g h, X.ker' ψ θ t P h g = thetaKO (X.ω' t) g h (fockF ψ θ false FA' FW (X.f' t) (σ' P)) := by
  have e1 : (frSgn true FA).cart = fun τ => -X.rA.s τ := funext fun τ => by rw [cart_frSgn_true, hA]
  have e2 : (frSgn false FA').cart = X.rA'.s := funext fun τ => by rw [cart_frSgn_false, hA']
  have hψ : IsStdChar D ψ (-1) := hX.isVac.1
  have hθ : IsInfFam θ := hX.isVac.2.inf
  have kW : ∀ ρ, ∃ e, IsEigB (X.rW.s ρ) (FW.onb ρ) e := fun ρ => ⟨_, hW ▸ isEigB_fr FW ρ⟩
  have kW' : ∀ ρ, ∃ e, IsEigB (X.rW.s ρ) (X.rW.B ρ) e := fun ρ => (hX.rigW.2.2 ρ).2.elim fun _ h => ⟨_, isEigB_of_onb h⟩
  obtain ⟨σ, hσ⟩ := exists_change (GlobalTheory.Grid.neg A) WW hψ hθ (fun τ => -X.rA.s τ) FA.onb X.rA.B X.rW.s FW.onb X.rW.B
    (fun ρ => isCartanInv_neg (hX.rigA.2.2 ρ).1) (fun ρ => (hX.rigW.2.2 ρ).1)
    (fun ρ => ⟨_, hA ▸ (isEigB_fr FA ρ).neg⟩) (fun ρ => (hX.rigA.2.2 ρ).2.elim fun _ h => ⟨_, (isEigB_of_onb h).neg⟩) kW kW'
  obtain ⟨σ', hσ'⟩ := exists_change A' WW hψ hθ X.rA'.s FA'.onb X.rA'.B X.rW.s FW.onb X.rW.B
    (fun ρ => (hX.rigA'.2.2 ρ).1) (fun ρ => (hX.rigW.2.2 ρ).1)
    (fun ρ => ⟨_, hA' ▸ isEigB_fr FA' ρ⟩) (fun ρ => (hX.rigA'.2.2 ρ).2.elim fun _ h => ⟨_, isEigB_of_onb h⟩) kW kW'
  refine ⟨σ, σ', fun t => ?_⟩
  have f1 := GlobalTheory.StageDict.fst_isFinF_frames X ψ θ α β νH S FA FW (congrFun e1) (fun τ => by rw [hW]) hX t
  have f2 := GlobalTheory.StageDict.isFinF_snd_frames X ψ θ α β νH S FA' FW (congrFun e2) (fun τ => by rw [hW]) hX t
  refine ⟨f1, f2, fun P g h => ?_, fun P g h => ?_⟩
  · unfold fockF GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle.Tri.ker
    rw [e1, ← hW, hσ _ f1.1]
    try rfl
  · unfold fockF GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle.Tri.ker'
    rw [e2, ← hW, hσ' _ f2.1]
    try rfl
end GlobalTheory.TopDict
