-- Prove2me | solution 1 for GlobalTheory.PenLoc.uloc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:03:54.419552+00:00
-- url     : https://prove2.me/submissions/e713c891-d8d7-436e-a360-92956ff9b69d

import Mathlib
import Definitions.hex_45.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepBeforeLastEqSSucc
import Definitions.hex_4e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleFreeLevelLeCompact
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnKernelDataCompatibleStepCharts
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtKStdOfTwist
import Definitions.hex_4e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPrimeRationalCosetSameOrbitIffLevel
import Definitions.hex_07.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReduction
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceProjectionEqOfPrimeComponentEq
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSwapR
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalData
import Definitions.hex_bf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BcPrVMemLevelVLOfMoves
import Definitions.hex_38.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTupleFreeValue
import Theorems.hex_3d.hex_d9.Thm_GlobalTheory_PenLoc_lev_facts
import Theorems.hex_69.hex_ce.Thm_GlobalTheory_PenLoc_pow_smul_rep_mem
import Theorems.hex_a6.hex_c4.Thm_GlobalTheory_PenLoc_mem_box_inv
import Theorems.hex_0a.hex_6c.Thm_GlobalTheory_PenLoc_seamGL_surj
import Theorems.hex_3b.hex_ab.Thm_GlobalTheory_PenLoc_transfer_rat
import Theorems.hex_45.hex_11.Thm_GlobalTheory_PenLoc_phi_stab_iff
import Theorems.hex_7d.hex_d0.Thm_GlobalTheory_PenLoc_prF_int
import Theorems.hex_fb.hex_6b.Thm_GlobalTheory_PenLoc_prF_inclE
import Theorems.hex_23.hex_f4.Thm_GlobalTheory_PenLoc_prF_eq_of_adAt
import Theorems.hex_e3.hex_d4.Thm_Formalism_ELL_FormalGroupPointsParam_sm
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_e4.hex_76.Thm_Formalism_FourierDecayAlt_P_B2x9_lev_mid
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_d1.hex_c8.Thm_Formalism_FourierDecayAlt_P_BranchingSystems_Sys_box
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e9.hex_de.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_mid
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_8b.hex_37.Thm_Formalism_FourierDecayAlt_P_Qb1_steps
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3d.hex_ef.Thm_Formalism_L2_Indef_IndefColsR_D_pos
import Theorems.hex_f7.hex_27.Thm_Formalism_L2_Indef_IndefRows_D_pos
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_Ker_qOf_pos
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_0d.hex_5a.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_idx
import Theorems.hex_99.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_phi
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_c9.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_compl
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_35.hex_21.Thm_Formalism_MainNotions_Lnk_Mod_reads
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_e1.hex_f8.Thm_GlobalTheory_AdForm_TwDat_Is_chOf_onto
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_00.hex_11.Thm_GlobalTheory_Fam_MovedJoin_adAt_kb_eq_frsF
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_f0.hex_ce.Thm_GlobalTheory_GO_ChRoot_qOf_pos
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_66.hex_c8.Thm_GlobalTheory_Mem_Col2_AdT_lev_mid
import Theorems.hex_b3.hex_8d.Thm_GlobalTheory_Mem_Col2_AdT_qOf_pos
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_27.hex_47.Thm_GlobalTheory_Mem_Col2_PtAt_repY_mem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_30.hex_13.Thm_GlobalTheory_SymBridge_ComplRes_rep
import Theorems.hex_eb.hex_c3.Thm_GlobalTheory_T_couplingCosetInFrames_shape_at_bad_prime
import Theorems.hex_11.hex_95.Thm_GlobalTheory_T_exists_rational_frames_near_adelic_at_bad_primes
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_14.hex_19.Thm_GlobalTheory_TopInv_repY_mem
import Theorems.hex_02.hex_99.Thm_GlobalTheory_TopLaw_repY_mem
import Theorems.hex_cb.hex_70.Thm_GlobalTheory_TwU_mem_seamP
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_56.hex_e0.Thm_PI_QnHermHaar_repY
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f3.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lev_mid
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepData GlobalTheory.SplitWeil
open ValuativeRel
open GlobalTheory GlobalTheory.PenLoc
set_option maxHeartbeats 2000000
namespace GlobalTheory.PenLoc
theorem _root_.solution {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {u : B.Word} {a : I.ι}
    {Ch₀ : ℕ → Type} (hOk : I.Ok) (hP : TC.Pins B X) (A : TwDat I l Z u a Ch₀) (hA : A.Is) (P : BadPr I a)
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (q : GlobalTheory.FinPl.SplitPt (I.rec7 l Z) k) (PP : HeightOneSpectrum (𝓞 (I.rec7 l Z).host.E)) (hPP : P.1 = PP)
    (hq : Formalism.L2.NTheta.IsIdemAt q.e PP) (s : ℕ) (W : GlobalTheory.TwBridge.TwData k) (ι : B.fields.E →+* k)
    (hι : ∀ x, q.pr (incA (I.rec7 l Z) x) = ι x)
    (hW : GlobalTheory.TwBridge.AtTwist (R := B.R) (k := k) I.sel (I.tup a) (I.cst a) B.embLL P ι s W)
    (hm : s + 1 ≤ B.R.m) (β : Ch₀ (s + 1)) (e : XIx (Fin B.R.k) (Fin B.R.t) (s + 1) ≃ Fin (B.R.N (s + 1)))
    (he : GlobalTheory.SymBridge.IsOrd GlobalTheory.SymBridge.xPos e)
    (hK : GlobalTheory.TwBridge.Lev.phi ι ((Equiv.sumEmpty _ (Fin 0)).trans e)
      (Formalism.L2.Col.frsF I.sel (I.tup a) (A.p0 (s + 1) β).1.1 P) ∈ ((W.T s B.R).lev (s + 1) 0 rfl).J)
    (M : ℕ) (hM : M = (I.cst a).M) (v : HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F)) (hv : Formalism.L2.Col.IsOver v PP)
    (κ : GL (Fin (B.R.N (s + 1))) (EF (I.rec7 l Z)))
    (hκ : κ ∈ Formalism.UG.UPts (sigD (I.rec7 l Z)) (gramN (I.rec7 l Z) (s + 1) hm) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F)) :
    Formalism.UG.bc (Formalism.UG.prV (E := (I.rec7 l Z).host.E) v) κ ∈ (A.K (s + 1) hm β).lev.Uloc v ↔
      locG (q.prF hq) ((Equiv.sumEmpty _ (Fin 0)).trans e) κ ∈ GlobalTheory.PenVol.cosStab ((W.T s B.R).lev (s + 1) 0 rfl).J (box _ (W.ϖ ^ M))
        (Submodule.Quotient.mk fun r => ι (Formalism.L2.Col.repY (A.p0 (s + 1) β).1.2 (e r))) := by
  subst hM
  subst hPP
  have hs := hW.steps
  have h1 : s + 1 + 1 = B.R.m := by omega
  have hm' : s + 1 < B.R.m := by omega
  obtain ⟨c, rfl⟩ := hA.chOf_onto _ hm β
  obtain ⟨fb, hfb⟩ := GlobalTheory.T.exists_rational_frames_near_adelic_at_bad_primes I hOk l Z a _ (A.kb _ (A.chOf _ c))
  have hL : Formalism.L2.Col.ChIdx.Ok I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.glob s :=
    (show B.R.m - 2 = s by omega) ▸ hOk.idx_ok a
  obtain ⟨hJ1, hJ2, hJ3⟩ := lev_facts hW hL (Idx.get c.1 hm') e he
  have hy0 : ∀ P', (Formalism.L2.Col.frsF I.sel (I.tup a) (A.p0 (s + 1) (A.chOf _ c)).1.1 P').symm
      (Formalism.L2.Col.repY (A.p0 (s + 1) (A.chOf _ c)).1.2) ∈ cosetIn ((I.stp u a (s + 1)).rep c) P' := fun P' => by
    rw [(hA.rep _ hm c).2]
    exact ((GlobalTheory.T.couplingCosetInFrames_shape_at_bad_prime I hOk u a _ _ P').2 h1).2.1 _ (PtAt.repY_mem _ h1)
  have hfin : AdT.ChiFin I l Z (A.K (s + 1) hm (A.chOf _ c)).lev := by
    obtain ⟨n, hn, h⟩ := hA.fin _ hm (A.chOf _ c)
    exact ⟨n, hn, fun κ _ => h κ⟩
  obtain ⟨hle, hge, -⟩ := AdT.lev_mid hOk hP (hA.reads _ hm) c hfb hfin hm' _ (fun _ => hy0) (fun _ _ _ => Iff.rfl)
  have hseam : GlobalTheory.TwU.seamP (AdT.sm I l Z) P.1 = P.1 := by
    ext x
    exact GlobalTheory.TwU.mem_seamP (AdT.sm I l Z) P.1 x
  have hq0 : ((Formalism.L2.Col.qOf P.1 : ℕ) : B.fields.E) ≠ 0 := Nat.cast_ne_zero.2 (GlobalTheory.GO.ChRoot.qOf_pos P.1).ne'
  have hbox := mem_box_inv hW.compl e (I.cst a).M _ (pow_smul_rep_mem (A.p0 (s + 1) (A.chOf _ c)) h1 P hW.nmem hq0)
  have hϖ : q.prF hq (Formalism.L2.Col.iA (I.rec7 l Z).host.F (I.rec7 l Z).host.E ((Formalism.L2.Col.qOf P.1 : ℕ) : (I.rec7 l Z).host.E)) = W.ϖ :=
    (prF_inclE q hq _).trans ((hι _).trans hW.compl.unif.symm)
  have hf := (hfb P).1
  rw [hseam] at hf
  have htr := fun g (hg : GlobalTheory.TwU.InFrame (i := s + 1) (AdT.sm I l Z) fb (I.cst a).D P κ g) =>
    transfer_rat (κ := κ) (AdT.sm I l Z) hJ1 hJ2 (q.prF hq) (prF_int q hq) hϖ ((W.unif _).2 le_rfl) ι
      (fun x => (prF_inclE q hq x).trans (hι x)) e ((hOk.idx_ok a).cst_ok.D_pos P) ((hOk.idx_ok a).depthQ P hW.nmem) _ _ hbox
      (fun x y => (prF_eq_of_adAt q hq _ _ (GlobalTheory.Fam.MovedJoin.adAt_kb_eq_frsF A hA P hW.nmem _ hm _ x y)).trans (hι _)) hK hf g
      (by unfold GlobalTheory.TwU.InFrame GlobalTheory.TwU.NearAt at hg; rw [hseam] at hg; exact hg)
  have hsc : ∀ y y', GlobalTheory.TwU.SameCoset (n := B.R.N (s + 1)) I.sel (I.tup a) (I.cst a) P y y' ↔
      ∀ r, Formalism.L2.Col.IntAt P.1 ((((Formalism.L2.Col.qOf P.1 : ℕ) : B.fields.E) ^ (I.cst a).M)⁻¹ * (y - y') r) := fun y y' => by
    unfold GlobalTheory.TwU.SameCoset
    rw [if_neg hW.nmem]
  constructor
  · intro h
    obtain ⟨g, z, hg, hin⟩ := hle P v (by rw [hseam]; exact hv) κ hκ h
    exact (htr g hin).1 ((phi_stab_iff hW.compl e hJ2 _ _ g).2
      ⟨(hJ3 g).2 ((GlobalTheory.TwU.exists_midLev_iff _ _ _ _ _ _ _ _).1 ⟨z, hg.1⟩), (hsc _ _).1 (hg.2 h1)⟩)
  · intro h
    obtain ⟨fb', hfb'⟩ := GlobalTheory.T.exists_rational_frames_near_adelic_at_bad_primes I hOk l Z a (B.R.N (s + 1))
      ((GlobalTheory.TwU.ratA (I.rec7 l Z).host.F (fb P))⁻¹ * κ * GlobalTheory.TwU.ratA (I.rec7 l Z).host.F (fb P))
    obtain ⟨g, hg⟩ := seamGL_surj (AdT.sm I l Z) (fb' P)
    have hin : GlobalTheory.TwU.InFrame (i := s + 1) (AdT.sm I l Z) fb (I.cst a).D P κ g := by
      have h2 := (hfb' P).1
      rw [← hg] at h2
      exact h2
    obtain ⟨a1, a2⟩ := (phi_stab_iff hW.compl e hJ2 _ _ g).1 ((htr g hin).2 h)
    obtain ⟨z, hz⟩ := (GlobalTheory.TwU.exists_midLev_iff I.Ch _ _ _ _ _ _ _).2 ((hJ3 g).1 a1)
    exact hge P v (by rw [hseam]; exact hv) κ hκ ⟨g, z, ⟨hz, fun _ => (hsc _ _).2 a2⟩, hin⟩
end GlobalTheory.PenLoc
