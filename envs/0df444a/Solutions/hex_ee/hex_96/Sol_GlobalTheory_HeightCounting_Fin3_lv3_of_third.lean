-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Fin3.lv3_of_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T09:11:17.210006+00:00
-- url     : https://prove2.me/submissions/2ea0bac5-478e-4379-8672-e4ecf8a8812f

import Mathlib
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0d.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThirdLevelOfGoodTwists
import Definitions.hex_a9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NchTOfTrue
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_62.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalHeckeDataStatement
import Definitions.hex_d3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NAllCWithLoc
import Definitions.hex_86.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReadingOfRowLiftFamilyMovedDataStatement
import Definitions.hex_81.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsT
import Definitions.hex_15.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinksAnalyticHypothesesOfWeilRepHarishChandra
import Definitions.hex_b3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwDatPsiValuesInLL
import Definitions.hex_f1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovedDataStateLocalisationsStatement
import Definitions.hex_ab.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedReadingsRelatedLocalizedAdelicDataStatement
import Definitions.hex_e9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesAtOfExpRelation
import Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricCharacterGridListKeptLocalizedStageStatement
import Definitions.hex_f7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GroupTieOfLocalCoefficientStatement
import Definitions.hex_ce.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRowOfLocalAllStatement
import Definitions.hex_5d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMotiveAdjointWithLevelsStatement
import Definitions.hex_f6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenAdjointOfReadRelationStatement
import Definitions.hex_63.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MotiveThetaOfReadRelationStatement
import Definitions.hex_6d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitenessOfHyp
import Theorems.hex_ed.hex_6b.Thm_GlobalTheory_HeightCounting_Fin3_builtEx
import Theorems.hex_e2.hex_50.Thm_GlobalTheory_HeightCounting_Fin3_allL_nonempty
import Theorems.hex_75.hex_a9.Thm_GlobalTheory_HeightCounting_Fin3_core_at
import Theorems.hex_63.hex_2a.Thm_GlobalTheory_HeightCounting_Fin3_rows_ex
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_3b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TDim_G_eq
import Theorems.hex_5f.hex_7a.Thm_Formalism_L2_Th1_F_LatOnly_G_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_6e.hex_e0.Thm_GlobalTheory_HeightCounting_Fin3_fitsL
import Theorems.hex_36.hex_46.Thm_GlobalTheory_HeightCounting_Fin3_keptL
import Theorems.hex_00.hex_49.Thm_GlobalTheory_IsHomothetic_G_eq
import Theorems.hex_5b.hex_3c.Thm_GlobalTheory_Mem_Top_TypesTrue_chiT_gen
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
import Theorems.hex_79.hex_e2.Thm_PI_ScalarPairDr_W_G_eq
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Fin3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w}
  {x : St P} (l : LC hL x)
variable {big : (Dof x).what₂.places.Pl → Finset ℂ} {L : LocAll (lay0 (Dof x))} (Sp : NdSpec l.a.A.pl l.mt.M l.c.ch big L.X L.T)
  (Au : AutSpec l.a.A l.mt.M l.c.tp.tup Sp.iq L.Y L.C) (ss : ∀ σ lam, IsSSRep (L.Z.rbar σ lam))
variable (al : AllL l L) (hLg : GlobalTheory.CoefDuty.Large (withLoc L))
variable {p0 : BaseLevelRowSide (w.D (oL x L).Z)} (Y : YT x L p0) (hY : YRel L Y)
namespace GlobalTheory.HeightCounting.Fin3
theorem _root_.solution (hW : GlobalTheory.Published.WeilRepresentationUnitaryPair) (hD : GlobalTheory.Published.DiscreteSeriesExists) (hP : PrN) (hA : ArchCmp hL)
    (hR : RowsAt P)
    (hE : GlobalTheory.CoefDuty.BuiltEx l.a.A l.mt.M l.c.ch l.c.tp.tup → GlobalTheory.CoefDuty.EvO l.a.A l.mt.M l.c.ch l.c.tp.tup fun D' =>
      GlobalTheory.CoefDuty.Large D' ∧ ∀ j v, 1 ≤ j → j ≤ (Dof x).R.m → ∀ v' : D'.what₂.places.Pl, HEq v' v → D'.what₂.etaJ j v' = P.q.eta j v)
    (hX : ∃ xd : ThData (Dof x), XdAll xd) (S : SExt) (Γ : GeoP) (N : NExt hL)
    (hN : ∀ Z p t nch n xd c, NEb hL K B f T w Z P.Wt p t nch n xd c →
      (∀ cDep : ℝ, ListSt cDep x → ListPin (w.st Z).toD7 t.r.z.R.toRealDat.toLevCh cDep K.s.b) →
      Nonempty (N K B f T w Z P.Wt p t nch n xd c)) :
    ∃ (Z : w.Lt) (v : Lv3 (prmR N S Γ).s K w Z), v.Wt = P.Wt ∧ Kept l.c.ch v.nch := by
  have hB := builtEx l hP
  obtain ⟨big, hbig⟩ := hE hB
  obtain ⟨L, hL'⟩ := hB big
  obtain ⟨hLg, he⟩ := hbig L hL'
  obtain ⟨Sp, ⟨Au⟩, ss⟩ := hL'
  obtain ⟨al⟩ := allL_nonempty l Sp Au ss hP hA
  obtain ⟨xd, hxd⟩ := hX
  obtain ⟨p, t, ⟨rx⟩, Y₁, hY₁, hz, ht⟩ := rows_ex x L hW hD hP hR fun j v h1 h2 => he j v h1 h2 v HEq.rfl
  obtain ⟨c, ⟨ne⟩, hp⟩ := core_at l Sp Au ss al hLg Y₁ hY₁ hxd t hz ht
  obtain ⟨nn⟩ := hN _ p t _ _ _ c ne hp
  have hg : GIs2 K w x.o.G := x.G_eq ▸ P.g
  exact ⟨(oL x L).Z,
    { g := hg, coh := P.coh, Wt := P.Wt, p0 := p, what₂ := t, rx := rx, nch := chD L l, n := nchD l Sp Au ss al hLg, xd := xdD L xd
      chiT := fun k v => TypesTrue.chiT_gen (fitsL L).grp k v, nx := ⟨c, nn⟩ }, rfl, keptL L l⟩
end GlobalTheory.HeightCounting.Fin3
