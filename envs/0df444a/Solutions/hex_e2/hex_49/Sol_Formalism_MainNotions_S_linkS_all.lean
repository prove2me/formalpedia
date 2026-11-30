-- Prove2me | solution 1 for Formalism.MainNotions.S.linkS_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:32:07.843529+00:00
-- url     : https://prove2.me/submissions/bfcbd91a-a64a-4209-81d7-d95087347af0

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_27.hex_84.Thm_Formalism_MainNotions_S_linkS_of_kudla_family
import Theorems.hex_dd.hex_d3.Thm_Formalism_MainNotions_S_half_le_CTu
import Theorems.hex_3e.hex_f2.Thm_Formalism_MainNotions_S_cYL_pos
import Theorems.hex_8a.hex_fb.Thm_Formalism_MainNotions_S_standing_hypotheses_hold_family
import Theorems.hex_53.hex_26.Thm_Formalism_MainNotions_S_radialChain_of_blockEstimate
import Theorems.hex_5f.hex_61.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_AdmF_of
import Theorems.hex_18.hex_5a.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_AdmF_of
import Theorems.hex_d0.hex_60.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_familyPlancherelOneParameter_of_frames
import Theorems.hex_49.hex_58.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_family_degree_ratio_unit_of_degree_and_prodBound
import Theorems.hex_fe.hex_02.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_family_moment_of_frames
import Theorems.hex_67.hex_9c.Thm_Formalism_MainNotions_BlockEstimateTheorem_AdmF_of
import Theorems.hex_75.hex_c0.Thm_Formalism_MainNotions_CayleySignature_AdmF_of
import Theorems.hex_76.hex_8a.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_AdmF_of
import Theorems.hex_6d.hex_c6.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_AdmF_of
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_92.hex_5c.Thm_Formalism_MainNotions_HereditaryPositivity_AdmF_of
import Theorems.hex_e6.hex_09.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_AdmF_of
import Theorems.hex_14.hex_c0.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_AdmF_of
import Theorems.hex_ee.hex_2d.Thm_Formalism_MainNotions_NonGenericAndKTwoTheorems_AdmF_of
import Theorems.hex_a4.hex_38.Thm_Formalism_MainNotions_OnePlaceEstimates_AdmF_of
import Theorems.hex_2f.hex_f8.Thm_Formalism_MainNotions_RadialChainStatements_AdmF_of
import Theorems.hex_c0.hex_e2.Thm_Formalism_MainNotions_RadialRuleConsequences_AdmF_of
import Theorems.hex_80.hex_34.Thm_Formalism_MainNotions_RadialRules_AdmF_of
import Theorems.hex_ec.hex_d1.Thm_Formalism_MainNotions_S0_family_statements_all
import Theorems.hex_43.hex_38.Thm_Formalism_MainNotions_S1_family_statements_all
import Theorems.hex_2d.hex_f7.Thm_Formalism_MainNotions_S5_family_statements_all
import Theorems.hex_e5.hex_d0.Thm_Formalism_MainNotions_VanishingOnXAndXPlusBranching_AdmF_of
import Theorems.hex_e1.hex_68.Thm_Formalism_MainNotions_VanishingOnXAndXPlusGlobal_AdmF_of
import Theorems.hex_fd.hex_21.Thm_Formalism_MainNotions_VanishingOnXAndXPlusGluing_AdmF_of
import Theorems.hex_75.hex_36.Thm_Formalism_MainNotions_VanishingOnXAndXPlusMass_AdmF_of
import Theorems.hex_2a.hex_35.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_AdmF_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.S
theorem _root_.solution
    (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
    (Gv : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Cnt.GaugeVol (Fm.D x i)) (Cw : ℝ)
    (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) u u', LoopTie (Fm.D x i) (Fm.L x i) (At x hx i) u u' Cw)
    (Zl : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LocalSplitGroups.TermLocs (Fm.D x i) (At x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ) (Vm : ∀ k r, ValMap k r) (Gm : HereditaryPositivity.GM)
    (ca : AdmissibleBoundsFromSource.AdmC) (a : UniformConstantsAndStatements.AdmC) (n0 : ℕ) (Ca : ℝ) (Cq : ℝ) (C3 : ℝ) (C3' : ℝ) (C4 : ℝ) (settingGapConstant : ℝ) (Cres : ℝ)
    (A : ℝ) (Cb : ℝ) (C : ℝ) (c7 : ℝ) (cb7 : ℝ) (Cβ : ℝ) (Cf : ℝ) (hilbertNinetyConstant : ℝ) (CB : ℝ) (Co : ℝ) (Cd : ℝ) (Cs : ℝ)
    (Cg₁ : ℝ) (Cg₂ : ℝ) (cD : ℝ) (C₁ : ℝ) (CL : ℝ) (Ca1 : ℝ) (Cv : ℝ) (K1 : ℝ) (K2 : ℝ) (E₀ : ℝ) (Eg : ℝ) (E₁ : ℝ)
    (E₂ : ℝ) (E₃ : ℝ) (Gg : ℝ) (GI : ℝ) (K0 : ℝ) (KA : ℝ) (Bq : ℝ) (B1 : ℝ) (B2 : ℝ) (Bgf : ℝ) (Bf : ℝ) (Ss : ℝ)
    (C₃ : ℝ)
    (C0 : ℝ) (h1 : 1 ≤ C0) (hL : AllLarge Fm ca C settingGapConstant)
    (H : AllHyp Fm At Gv Cw Y Zl cN Vm Gm ca a n0 Ca Cq C3 C3' C4 settingGapConstant Cres A Cb C c7 cb7 Cβ Cf hilbertNinetyConstant CB Co Cd Cs Cg₁ Cg₂ cD C₁ CL Ca1 Cv K1 K2 E₀ Eg E₁ E₂ E₃ Gg GI K0 KA Bq B1 B2 Bgf Bf Ss C₃ C0 h1)
    (iTu : TuSize Fm) : LinkS Fm C0 := by
  obtain ⟨hVG, hR, hC, hA, hca, hC1, hcL, ha1, ha2, hCh, hβ, hCf, hK1, hCo, hBq, hB1, hilbertNinetyConstant_pos, hStdR, s76, s71a, s71b, s27a, s27b, s27c, s29n, s29k, familyGenericCountBound, familyNongenericCountBound, s48b, s30, s26, s26b, s28a, s48, s28c, s28b, s28d, s28, s25a, s25, s25b, s07c, s07b, s07a, s47, pExp, pId, p2a, p2ag, familyVolumeLowerBound, pG, pIdG, familyStandingLowerBound, pAbs, pCells, pVol, pMain, pM, pDec, pDens, pCnt, pForm, pArith, familySettingGapBound, pRk, familyGlobalEighth, familyGlobalNinth, pSW, pForm5, pE, pTl, pSum, pDl, familyHilbertNinety, pSchur, pHH, pVol5, pAmp, pFr, pStd, pTF, pMom, pSH, pRg, pStep, pProd, pBL, permutedRowProductSplitSum, pd, pp, pw, pl, p71, psg, p3d, familyWeylLawBound, familySchurOrthogonality, lWitt, familyMassFirstBound, weylLawBound, lDTau, lDS, schurLemma, lMink, familySchurSetting, l26, familyGlobalSixth, familyGlobalSeventh, l30, familyMassSecondBound, lmult, lhad, ltr, lmk, lWeylU, familyWeylBound, lGlue, lKron, literatureStatementsS1, iRes, familyMassIdentity, familyMassRatio, familyMassSecondLine, familyTheoremThreeBound, iM1', iM2', iSW, iM1'', iMV, familyMassExponential⟩ := H
  obtain ⟨hCl, hCl3, h48C, hC', hGam, hk8⟩ := hL
  obtain ⟨i₀⟩ := Fm.Ix_zero

  have S1all : ∀ Cu, ∃ Bg', ∀ Cg ≥ a.Cg, BlockEstimateTheorem.OrbitValuationBound Fm Gm ca.CA ca.CA' 5 ∧
      OnePlaceEstimates.FamilyTargetsAtConstants Fm a.Ch a.Aw Cu Cg Bq Bg' B1 B2 a.Cb a.secondBesselConstant Bgf Bf := fun Cu => by
    obtain ⟨Bg', s47'⟩ := s47 Cu
    refine ⟨Bg', fun Cg hCg => ?_⟩
    have := S1.family_statements_all (CB := CB) (Co := Co) (Cd := Cd) (Cs := Cs) (Cg₁ := Cg₁) (Cg₂ := Cg₂) (c := cD) (C₁ := C₁) Fm Gm 5
      CL Ca1 Cv K1 K2 E₀ Eg E₁ E₂ E₃ Gg GI K0 KA ca.CA ca.CA' a.Ch a.Aw Cu Cg Bq Bg' B1 B2 a.Cb a.secondBesselConstant Bgf Bf Ss C₃
      hK1 hCo s25a s25 s25b s07c s07b s07a (s47' Cg hCg) pBL permutedRowProductSplitSum pd pp pw pl p71 psg (p3d Cg hCg) literatureStatementsS1
    exact ⟨this.2.2.2.2.1, this.2.2.2.2.2⟩
  obtain ⟨Bg0, hS1⟩ := S1all 0
  obtain ⟨hThA, h47⟩ := hS1 a.Cg le_rfl
  have h07 : RadialChainStatements.OrbitValuationBound Fm ca.CA ca.CA' 5 Vm := radialChain_of_blockEstimate Fm Vm Gm hVG _ _ _ hThA
  have hB1' : ∀ x (i : Fm.Ix x), OnePlaceEstimates.RotatedSumBound (Fm.D x i) a.Ch a.Cg a.Cb := fun x i => (h47 x i).2.1
  have hB2' : ∀ x (i : Fm.Ix x), OnePlaceEstimates.PathWeightComponents (Fm.D x i) a.secondBesselConstant := fun x i => (h47 x i).2.2.1
  have hB3' : ∀ x (i : Fm.Ix x), OnePlaceEstimates.ConclusionB3 (Fm.D x i) a.Aw a.Ch a.Cgw a.Cbw := fun x i => by
    rw [ha1, ha2]; exact (h47 x i).2.2.2.1
  have h90 : OnePlaceEstimates.FamilyBesselFormulas Fm := fun x i => (h47 x i).2.2.2.2.1
  have h93 : OnePlaceEstimates.FamilySubmultiplicativeNorm Fm a.Ch a.Cg Bq B1 B2 := fun x i => (h47 x i).2.2.2.2.2.2.2.2.2.2.1
  have hUB : ∀ Cn, ∃ Cs₀ Cs', ∀ Cs ≥ Cs₀, OnePlaceEstimates.FamilyUniformityTheoremBPrime Fm a.Ch Cn Cs Cs' a.Cb := fun Cn => by
    obtain ⟨Bg', h⟩ := S1all Cn
    exact ⟨a.Cg, Bg', fun Cs hCs x i => ((h Cs hCs).2 x i).2.2.2.2.2.2.2.2.1⟩

  have h26 : ThinScalesBound.FamilyThinScalesBound Fm Cq := s26 l26
  have h26b : JointEigenvalueBoundsFromAnyDatum.OrbitValuationBound Fm Zl cN := s26b (JointEigenvalueBoundsFromAnyDatum.AdmF_of Fm Zl cN ⟨Cq, h26⟩ familyGlobalSixth familyGlobalSeventh familyGlobalEighth familyGlobalNinth)

  have h30 := s30 l30

  have h27 : ∀ Cg cb Cu cT CT C0, LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm C0 Cg cb Cu cT CT := fun Cg cb Cu cT CT C0 =>
    s27c C0 Cg cb Cu cT CT familyMassRatio familyMassSecondLine (pRk C0 Cg cb Cu cT CT)
  have hPT : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyPlancherelOneParameter Fm Cg cb Cu cT CT C0 C1' := fun Cg cb Cu cT CT C0 C1' => by
    obtain ⟨Ca5, hCa5, hAmp⟩ := pAmp Cg cb Cu cT CT C0 C1'
    exact AuxiliaryNormPrimes.familyPlancherelOneParameter_of_frames Fm Cg cb Cu cT CT C0 C1' a.Ch Cβ Ca5 Cf a.Cb hCh hβ hCa5 hCf hUB hAmp pFr
      (pStd _ _ _ _ _ _) (pTF _ _ _ _ _ _)
  have hMOM : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyArchimedeanMomentBound Fm Cg cb Cu cT CT C0 C1' := fun Cg cb Cu cT CT C0 C1' =>
    AuxiliaryNormPrimes.family_moment_of_frames Fm Cg cb Cu cT CT C0 C1' a.Ch Cβ a.Cg Bq B1 B2 hCh.le hβ h93 pMom pSH (pStd _ _ _ _ _ _)
      (pTF _ _ _ _ _ _) (pRg _ _ _ _ _ _)
  have hJ : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyDegreeRatioUnitStep Fm Cg cb Cu cT CT C0 C1' := fun Cg cb Cu cT CT C0 C1' =>
    AuxiliaryNormPrimes.family_degree_ratio_unit_of_degree_and_prodBound Fm Cg cb Cu cT CT C0 C1' hilbertNinetyConstant h90 (pStep _ _ _ _ _ _ _) (pProd _ _ _ _ _ _)
  obtain ⟨-, -, -, h28b, -, h28⟩ := S5.family_statements_all Fm Cw At Y ca.cL
    s28a s48 s28c s28b s28d s28 h27 hPT hMOM hJ iM1'' iMV familyMassSecondBound lmult lhad ltr lmk familyWeylBound lGlue lKron pSW pForm5 pE pTl
    pSum pDl familyHilbertNinety pSchur pHH pVol5 lWeylU

  have hGiv : LocalBesselAndTopKernel.GivOk C0 (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu :=
    ⟨h1, by have := cYL_pos Fm; linarith, by norm_num, by norm_num, by norm_num, half_le_CTu Fm iTu⟩
  obtain ⟨hT, -⟩ := S0.family_statements_all Fm At Gv Cw Y Zl cN Vm (gS Fm C0 h1) ca a Ca Cq C3 C3' C4 settingGapConstant a.Ch Cβ a.Cg Bq B1 B2 0 i₀
    hGiv hca hGam hCl hC' hC1 h48C hCh.le hβ hBq hB1
    s71a s71b s27a s27b s29n s29k familyGenericCountBound familyNongenericCountBound s76 s48b h07 h26 h26b h30.2.1 h28 (hcL ▸ h28)
    (fun Cg cb Cu cT CT C0 => (h28b.2.2.2 Cg cb Cu cT CT C0 1).1) h28b.1 h28b.2.1 hB1' hB2' hB3' h93
    pExp pId p2a p2ag familyVolumeLowerBound pG pIdG familyStandingLowerBound pAbs pCells pVol pMain pM pDec pDens pCnt pForm pArith familySettingGapBound (pRk _ _ _ _ _ _)
    pMom pSH pStd pTF
    familyWeylLawBound familySchurOrthogonality lWitt familyMassFirstBound weylLawBound lDTau lDS schurLemma lMink familySchurSetting familyMassIdentity familyMassRatio familyMassSecondLine familyTheoremThreeBound iM1' iM2' iSW familyMassExponential
  exact linkS_of_kudla_family Fm (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 Cres n0 A Cb C c7 cb7 h1 hC hA hCl.le hCl3
    (standing_hypotheses_hold_family Fm C0 h1 ⟨hk8, iTu, iRes⟩) hR hT s30 l30
end Formalism.MainNotions.S
