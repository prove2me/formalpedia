-- Prove2me | solution 1 for GlobalTheory.LineIdeal.top_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:08:05.516722+00:00
-- url     : https://prove2.me/submissions/0102e737-ff1c-4260-9a4d-8ed05921a82d

import Mathlib
import Definitions.hex_27.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MemLineIff
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_e1.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeRationalLineTraceFractionalIdeal
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSuppVecLocEq
import Definitions.hex_76.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RangeBesselAnisotropicEmbeddingEqSecondModelSubg
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizer
import Definitions.hex_8f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntOfSmul
import Theorems.hex_30.hex_30.Thm_GlobalTheory_LineIdeal_int_of_smul
import Theorems.hex_4c.hex_0f.Thm_GlobalTheory_LineIdeal_isU_of_norm
import Theorems.hex_2e.hex_d1.Thm_GlobalTheory_LineIdeal_kap_test
import Theorems.hex_32.hex_34.Thm_GlobalTheory_LineIdeal_top_norm
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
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
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_b1.hex_49.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_neg
import Theorems.hex_b2.hex_97.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_neg
import Theorems.hex_d7.hex_67.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_neg
import Theorems.hex_69.hex_e6.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_neg
import Theorems.hex_e7.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_neg
import Theorems.hex_20.hex_30.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_neg
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_85.hex_77.Thm_Formalism_MainNotions_G_Joints_HomD_neg
import Theorems.hex_0b.hex_ec.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_neg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_8e.hex_57.Thm_Formalism_NG_IdemLiftAlt_mul_mem_left
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_62.hex_e1.Thm_GlobalTheory_FinPlLoc_idem_mem_intAt
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff
import Theorems.hex_31.hex_52.Thm_GlobalTheory_GoodPos_IsU_neg
import Theorems.hex_ef.hex_c1.Thm_GlobalTheory_GoodPos_herm_smul
import Theorems.hex_18.hex_6b.Thm_GlobalTheory_GoodPos_inU_val
import Theorems.hex_0b.hex_0a.Thm_GlobalTheory_GoodPos_line_gen
import Theorems.hex_ec.hex_8c.Thm_GlobalTheory_GoodPos_line_norm
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_IwaPlace_LocSD_hermAt_mem_idAt
import Theorems.hex_b4.hex_58.Thm_GlobalTheory_IwaPlace_LocSD_isSDAt_latV
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_d0.hex_e6.Thm_PI_TermsAtPtFiniteW_IntE_neg
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.LineIdeal
open GlobalTheory.GoodPos
variable {D : D7}
namespace GlobalTheory.LineIdeal
theorem _root_.solution {L L'' S : HSp D} (hS : 0 < S.rank) (τ : Matrix (Fin L.rank) (Fin L''.rank) D.host.E) {ζ : Fin L.rank → D.host.E}
    {ζ₀ : Fin L''.rank → D.host.E} (hζ : IsLineVec L ζ) (hζ₀ : IsLineVec L'' ζ₀) {lam : D.host.E} (hlam : lam ≠ 0)
    (hn : lam * star lam * (star ζ ⬝ᵥ L.gram *ᵥ ζ) = -(D.host.xi0 * star D.host.xi0) * (star ζ₀ ⬝ᵥ L''.gram *ᵥ ζ₀))
    (hτ : τ *ᵥ ζ₀ = lam • ζ) {LL : Lat L} {LZ : Lat L''} {LS : Lat S} (hLL : IsSelfDualC L LL) (hLZ : IsSelfDualC L'' LZ)
    (hLS : IsSelfDualC S LS) {x : Pl D} {α : (AE D)ˣ}
    (hα : ∀ (S : HSp D) (L : Lat S) y, y ∈ latA S L (· = x) ↔ ((α⁻¹ : (AE D)ˣ) : AE D) • y ∈ latV S L (· = x))
    (hμ : ∀ a ∈ idAt D (· = x), a • ratV ζ₀ ∈ latV L'' LZ (· = x) ↔ a ∈ intAt D (· = x))
    (hk : ∀ w ∈ latO S L'' (LS : Set _) (LZ : Set _) (· = x), kap τ S w ∈ latO L S (LL : Set _) (LS : Set _) (· = x)) :
    ∀ a ∈ idAt D (· = x), a • ratV ζ ∈ latV L LL (· = x) ↔
      (((α * (xiU D * cU α)⁻¹ * inU lam hlam)⁻¹ : (AE D)ˣ) : AE D) * a ∈ intAt D (· = x) := by
  obtain ⟨e, he0, hg⟩ := line_gen hζ hLL.1 x
  have hne := line_norm (μ := inU e he0) hζ hLL hg
  have hn0 := (line_norm (μ := 1) hζ₀ hLZ (x := x) fun a ha => by rw [inv_one, Units.val_one, one_mul]; exact hμ a ha).neg
  rw [Units.val_one, RingHom.map_one, one_mul, one_mul] at hn0
  have hsd := LocSD.isSDAt_latV D S LS x hLS
  have hi := idem_mem_intAt (D := D) (· = x)
  generalize hm' : α * (xiU D * cU α)⁻¹ * inU lam hlam = m
  obtain ⟨f3, hmn⟩ := top_norm hlam hn α hm'
  have f1 := m.mul_inv
  have g4 : cA D (m : AE D) * cA D ((m⁻¹ : (AE D)ˣ) : AE D) = 1 := (cU m).mul_inv
  have g5 : incA D e * incA D e⁻¹ = 1 := (inU e he0).mul_inv
  rw [← hmn] at hn0
  rw [inU_val] at hne
  have hU : IsU x (incA D e * (m⁻¹ : (AE D)ˣ)) := by
    refine isU_of_norm (int_of_smul hS hLS fun s₀ hs₀ => ?_) fun a ha => ?_
    · refine (hsd.2.2 ((incA D e * (m⁻¹ : (AE D)ˣ)) • s₀) fun i => Ideal.mul_mem_left _ _ (hsd.1 _ hs₀ i)).2 fun s hs => ?_
      have h2 := kap_test τ hτ hLL hLZ hLS hα hμ hk
        ((hg _ (Ideal.mul_mem_left _ (incA D e) hi.1)).2 (by rwa [← mul_assoc, mul_comm _ (incA D e), g5, one_mul])) hs₀ hs
      have e2 := herm_smul S (incA D e * (m⁻¹ : (AE D)ˣ)) 1 s₀ s
      rw [one_smul, RingHom.map_one, mul_one] at e2
      have hid := LocSD.hermAt_mem_idAt (hsd.1 _ hs₀) s
      rw [e2, hn0 _ (Ideal.mul_mem_left _ _ hid)]
      rw [← f3] at h2
      have e3 := (mem_idAt_iff _ _).1 hid
      convert h2 using 1
      generalize incA D (star ζ ⬝ᵥ L.gram *ᵥ ζ) = t
      linear_combination (cA D m * t * incA D e * hermAt S s₀ s) * f1 - (cA D m * t * incA D e) * e3
    · rw [hne a ha, hn0 ((incA D e * (m⁻¹ : (AE D)ˣ) * cA D (incA D e * (m⁻¹ : (AE D)ˣ))) * a) (Ideal.mul_mem_left _ _ ha),
        RingHom.map_mul (cA D)]
      refine iff_of_eq (congrArg (· ∈ _) ?_)
      generalize incA D (star ζ ⬝ᵥ L.gram *ᵥ ζ) = t
      linear_combination (-incA D e * cA D (incA D e) * t * a * (cA D m * cA D (m⁻¹ : (AE D)ˣ))) * f1 -
        (incA D e * cA D (incA D e) * t * a) * g4
  intro a ha
  rw [hg a ha, hU _ (Ideal.mul_mem_left _ _ ha)]
  refine iff_of_eq (congrArg (· ∈ _) ?_)
  linear_combination (((m⁻¹ : (AE D)ˣ) : AE D) * a) * g5
end GlobalTheory.LineIdeal
