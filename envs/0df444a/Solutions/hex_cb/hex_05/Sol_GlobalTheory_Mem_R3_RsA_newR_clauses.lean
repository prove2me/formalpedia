-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RsA.newR_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T12:39:35.832066+00:00
-- url     : https://prove2.me/submissions/da921e25-732c-4e62-9916-5c009ce48643

import Mathlib
import Definitions.hex_fd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicReadingDefiniteFormsGivenCoefficientStatement
import Definitions.hex_f9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseCoefficientSpacesIsometricMapsStatement
import Definitions.hex_76.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeedAtReadingKeeping
import Definitions.hex_21.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicCharacterEqProdSuperdiagonalSum
import Definitions.hex_24.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEmbOfRangeLe
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReferenceTupleLiftFormsPassToCoeffEnlargement
import Definitions.hex_7d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseWeightEqForcedLiftWeightStatement
import Definitions.hex_ee.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Forms
import Definitions.hex_5f.hex_86.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefAEqOfHeq
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CrdOver
import Definitions.hex_bd.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RSideA
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_b1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteFormsReadingResetBaseEnlargement
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_9e.hex_9d.Thm_Formalism_LatticeBaseChangeAlt_BQuot_levels
import Theorems.hex_52.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_levels
import Theorems.hex_92.hex_e0.Thm_Formalism_MainNotions_Gaps_T0_SumDat_Ok_levels
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_e0.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LabelSettingScalars_GoodTypes_record
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_a3.hex_16.Thm_GlobalTheory_SignsAtTypePrimes_signsAtG
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_ThetaMove_Dom_refl
import Theorems.hex_ec.hex_a9.Thm_GlobalTheory_ThetaMove_Full_inf
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RsA
open Formalism.IndefR.Mult Formalism.IndefR.Datum
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.Mem.R3.RsA
theorem _root_.solution (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd)
    (ΛY : type_of% R.ΛY) (ΛV : type_of% R.ΛV) (ΛW : type_of% R.ΛW) (βY : type_of% R.βY) (βW : type_of% R.βW)
    (cX : CoefA D.sp.X') (cV : ∀ i, CoefA (Vc D i))
    (pl : Pl0 → Pl D.host.E) (Sb : Finset (Pl D.host.E)) (B : Seed.BType A3 (newL R.toLevCh ΛY ΛV ΛW βY βW) cX cV pl) (plI : I0 → Pl D.host.E)
    (SF : Finset (HeightOneSpectrum (𝓞 D.host.F))) (prX : cX.W →ₗ[ℂ] SmT R.MX →ₗ[ℂ] ℂ)
    (hL : (newL R.toLevCh ΛY ΛV ΛW βY βW).Is A3.A.μ0) (h0 : R.toRealDat.Pre0 F.lv2) (ht : R.IsTup) (hk : Keep R.toRealDat F.lv2 cG)
    (hfr : Seed.Frm.FramesExistDiagonal D R.Pg → Seed.Frm.NormalFrameConditionsDiagonal R.Pg βY βW)
    (hcX : cX.Is) (hcV : ∀ i, (cV i).Is) (hpr : IsDualPair R.θ R.MX cX prX) (hPr : Seed.PrIso R.MX cX prX)
    (hb : Seed.BrgL A3 (newL R.toLevCh ΛY ΛV ΛW βY βW) R.eG cX cV pl Sb B plI SF) :
    (newR R (newL R.toLevCh ΛY ΛV ΛW βY βW) R.eG cX cV pl Sb B plI SF prX).toRealDat.Pre0 F.lv2 ∧
    (newR R (newL R.toLevCh ΛY ΛV ΛW βY βW) R.eG cX cV pl Sb B plI SF prX).IsInert ∧
    (newR R (newL R.toLevCh ΛY ΛV ΛW βY βW) R.eG cX cV pl Sb B plI SF prX).IsTup ∧
    (newR R (newL R.toLevCh ΛY ΛV ΛW βY βW) R.eG cX cV pl Sb B plI SF prX).AllPlaces ∧
    Keep (newR R (newL R.toLevCh ΛY ΛV ΛW βY βW) R.eG cX cV pl Sb B plI SF prX).toRealDat F.lv2 cG := by
  have hsub : R.Pg ⊆ Sb := by rw [hb.sb]; exact Finset.Subset.refl _
  refine ⟨⟨hL, hb.red_R, hb.red_L, h0.levels, h0.record, ⟨hb.tie, hsub, hb.roots, hb.pl_onto, hb.degR, hb.degL, hb.muVal,
      hb.etaVal⟩, h0.inf, h0.vpos, hcX, hcV, hpr, h0.order, h0.std⟩, ⟨hb.in_tie, hb.in_onto, hb.in_R, hb.in_L, hb.in_SF⟩,
      ⟨ht.1, ht.2, ht.3, ht.4, ht.5⟩, hb.sb, ⟨h0.std, ?_, hfr, hk.beta, hPr, hk.grp, hk.psi, hk.guard, hk.valKs, hk.frameKs, hk.levKs⟩⟩
  refine hk.grp.elim fun plg h => h.elim fun iso h => ?_
  exact GlobalTheory.SignsAtTypePrimes.signsAtG _ _ _ _ _ _ _ _ cG h0.std hk.psi ⟨plg, iso, h.1, h.2.2.1, h.2.2.2⟩
end GlobalTheory.Mem.R3.RsA
