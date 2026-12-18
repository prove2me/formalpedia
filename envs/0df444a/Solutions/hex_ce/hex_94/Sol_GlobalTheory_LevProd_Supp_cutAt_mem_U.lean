-- Prove2me | solution 1 for GlobalTheory.LevProd.Supp.cutAt_mem_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:48:25.868091+00:00
-- url     : https://prove2.me/submissions/50579840-69d1-4262-9a58-2425391b6412

import Mathlib
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepIndexLeS
import Definitions.hex_b9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsContinuousLocalGLEmbeddingSplitPlace
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_80.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlacesMul
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalData
import Definitions.hex_f3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtToEAfEqZero
import Definitions.hex_46.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryClassRepresentativesBijective
import Definitions.hex_97.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentMulEntryEqZeroOfCutInverse
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_e7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsUnique
import Definitions.hex_53.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryLatticeOpenStatement
import Definitions.hex_71.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryLatticeIndexValue
import Theorems.hex_f0.hex_b8.Thm_GlobalTheory_LevProd_Supp_cutAt_mem
import Theorems.hex_f5.hex_d8.Thm_GlobalTheory_LevProd_Supp_cutAt_eq_one
import Theorems.hex_18.hex_a2.Thm_GlobalTheory_LevProd_Supp_suppAt_cutAt
import Theorems.hex_c1.hex_bb.Thm_GlobalTheory_LevProd_Supp_locHom_cutAt
import Theorems.hex_67.hex_84.Thm_GlobalTheory_LevProd_Supp_mem_U_iff
import Theorems.hex_a2.hex_4b.Thm_GlobalTheory_LevProd_Supp_transfer
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_32.hex_38.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_GTAlt_transfer
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_96.hex_9c.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_transfer
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_87.hex_2d.Thm_Formalism_SLP_P_transfer
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_EX_DQ_TwAllAt_twAt
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_0a.hex_6d.Thm_GlobalTheory_FrameFibre_exists_gl
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_03.hex_39.Thm_GlobalTheory_LevIdx_eq_locHom_iff
import Theorems.hex_70.hex_6c.Thm_GlobalTheory_LocEmb_exists_gl
import Theorems.hex_15.hex_5d.Thm_GlobalTheory_LocGrp_transfer
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_9b.hex_1b.Thm_GlobalTheory_Orb_IsFinFamily_transfer
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_SecRingIso_PresMul_transfer
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fc.hex_02.Thm_GlobalTheory_T_true_geometry_lattice_open
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_a6.hex_23.Thm_PI_StabSplit_mem_U_iff
import Theorems.hex_4e.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianLatticeMaps_exists_gl
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepData GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.LevProd GlobalTheory.LevProd.Supp
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX} {W : RealPack ex} {u : B.Word} {a : GeoAll W u}
set_option maxHeartbeats 2000000
namespace GlobalTheory.LevProd.Supp
theorem _root_.solution (hW : AllTrue W) (ha : a.Is) (hTr : a.True) (j : ℕ) (hj : j + 2 ≤ B.R.m) {t t' : W.P.T} (J : QJ a t)
    (hJ : J.Reads) (α : J.Ch j) (J' : QJ a t') (hJ' : J'.Reads) (α' : J'.Ch j)
    {g : GA (I.rec7 l Z) ((I.rec7 l Z).sp.X j)} (hg : g ∈ relax J j hj α) (v : GlobalTheory.FinPl.Pl (I.rec7 l Z)) (hv' : ¬ twAt J' v) :
    cutAt _ v g ∈ J'.A.U j (J'.ι j α') := by
  obtain ⟨⟨hsup, hgf⟩, hphi⟩ := Subgroup.mem_inf.1 hg |>.imp_left Subgroup.mem_inf.1
  by_cases hv : twAt J v
  · obtain ⟨i, rfl⟩ := hv
    obtain ⟨gl, -, h1, h2⟩ := GlobalTheory.LocEmb.exists_gl _ _ (J.G i).q ((I.rec7 l Z).sp.X j)
      (XIx (Fin (I.rec7 l Z).R.k) (Fin (I.rec7 l Z).R.t) j) ((J.G i).FX j (Nat.le_succ_of_le (step_index_le_s J i hj)))
    have hy : phi J j hj g i ∈ KO (J.G i).k _ := (Subgroup.mem_pi _).1 (Subgroup.mem_comap.1 hphi) i (Set.mem_univ _)
    rw [h2 (cutAt _ (J.G i).q.v g) (phi J j hj g i) (suppAt_cutAt _ _ g)
      ((GlobalTheory.LevIdx.eq_locHom_iff _ _ _ _ _).2 (locHom_cutAt _ _ _ hgf).symm)]
    exact GlobalTheory.T.true_geometry_lattice_open W hW u a ha hTr j hj t' J' hJ' α' t J hJ i hv' gl h1 _ hy
  · have hle : J.A.U j (J.ι j α) ⊔ GlobalTheory.FinPl.grpAt _ (twAt J) ≤ (J.A.U j (J.ι j α)).comap (cutAt _ v) := by
      refine sup_le (fun x hx => ((mem_U_iff hJ.is j (by omega) _ x).1 hx).2 v) fun x hx => ?_
      rw [Subgroup.mem_comap, cutAt_eq_one _ hv hx]
      exact one_mem _
    exact transfer hW ha hTr j hj J hJ _ J' hJ' _ (P := (· ∈ ({v} : Finset _)))
      (fun w hw h => hv (Finset.mem_singleton.1 hw ▸ h)) (fun w hw h => hv' (Finset.mem_singleton.1 hw ▸ h)) (cutAt_mem _ v g) (hle hsup)
end GlobalTheory.LevProd.Supp
