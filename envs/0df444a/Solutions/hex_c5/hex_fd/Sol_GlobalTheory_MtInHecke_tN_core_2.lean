-- Prove2me | solution 2 for GlobalTheory.MtInHecke.tN_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:51:15.298456+00:00
-- url     : https://prove2.me/submissions/c7417cfa-337f-40f1-8052-14b54e3fdca6

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
import Definitions.hex_da.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TranslatedStdLatticeLatticeComparisonRational
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_f3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeExpNegOneOfLtOne
import Definitions.hex_61.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpaceStatement
import Definitions.hex_9a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormFunctionValuesMemCoefficientLatticeStatement
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorKeepsRationalIntegralLevelForms
import Theorems.hex_fa.hex_6b.Thm_GlobalTheory_MtInHecke_tN_val
import Theorems.hex_83.hex_0f.Thm_GlobalTheory_MtInHecke_ext_mem_span
import Theorems.hex_c9.hex_4f.Thm_GlobalTheory_MtInHecke_clear_den
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_MtInHecke_inv_smul_locP
import Theorems.hex_cd.hex_25.Thm_P2M_GlobalTheory_MtInHecke_line__e5328dad038e
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_10.hex_15.Thm_Formalism_L2_SG_Pf_unitaryCongruence_pres
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_de.hex_ef.Thm_GlobalTheory_MtInRat_toGf_bij_ratIso
import Theorems.hex_c7.hex_31.Thm_GlobalTheory_MtIn_lvlForm_adelic_basis
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7f.hex_a8.Thm_GlobalTheory_TSetDenom_tSet_denominator
import Theorems.hex_6b.hex_41.Thm_GlobalTheory_T_adelicFormFunction_values_mem_coefficientLattice
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtInHecke
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.MtInHecke
theorem _root_.solution {V : HSp D} {c : CoefA V} (P : principalLevelFrame.RowPsi V V.rank) (hg : V.gram = 1) (hV : Seed.FrmC.StdLat V) (hU : UnitFr P)
    {J : Subgroup (Bridge.Gf V)} {χ : J →* ℂˣ} {Qg : Subgroup (Bridge.Gf V)} {ch : Qg →* ℂˣ}
    {G₀ : Type} [Group G₀] [Fintype G₀] (S : CSD D.what₂.LL) (act : Representation D.what₂.LL G₀ S.Forms)
    (pres : Bridge.ClassPres (Bridge.ratF V) S D.what₂.embLL c.coef.ρ J χ) (tie : Bridge.ActTie (Bridge.ratF V) pres Qg ch act)
    (P₀ : Subgroup G₀) (ψ : P₀ →* D.what₂.LLˣ) (lam : D.what₂.Tau → DomWeight V.rank)
    (c0 : VV D.what₂.LL lam →ₛₗ[D.what₂.embLL] c.W) (pair del) (hmap : Bridge.CoefMapTie V c.coef c0 (rhoVr (labLL D) lam))
    (hcoef : Bridge.CoefTie V c.coef pres lam c0 pair (nabAtr (labLL D) lam) del)
    (hlev : ∀ k ∈ J, ∀ h, Bridge.hLat V (h * k) = Bridge.hLat V h)
    (hint : ∀ k : J, ∃ z : 𝓞 D.what₂.LL, D.what₂.embLL (z : D.what₂.LL) = (χ k : ℂ))
    (Js : Subgroup (Formalism.AUTREP.GAf D.host.E V.rank)) (TS : Set (Formalism.AUTREP.GAf D.host.E V.rank → c.W))
    (htype : ∀ F : Bridge.Gf V → c.W, F ∈ cutSp (Bridge.ratF V) c.coef.ρ J χ Qg ch tie.red P₀
      ((Units.map D.what₂.embLL.toMonoidHom).comp ψ) ↔ (fun g => F (toGf P g)) ∈ TS)
    (s : ReciprocityTheory.Aut.SplitPlace D.host.E) (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E)) (k : ℕ)
    (hϖ : Formalism.AUTREP.IsUnif D.host.E s.v ϖ) (hTS : ∀ f ∈ TS, NG.tN Js s ϖ k f ∈ TS) (x) :
    ∃ x', (fun g => pres.ext (lvlForm S act P₀ ψ x').1 (toGf P g)) =
        NG.tN Js s ϖ k (fun g => pres.ext (lvlForm S act P₀ ψ x).1 (toGf P g)) ∧
      ∀ 𝔴 : HeightOneSpectrum (𝓞 D.what₂.LL), (∀ p : ℕ, p.Prime → s.Above p → (p : 𝓞 D.what₂.LL) ∉ 𝔴.asIdeal) →
        x ∈ S.lvlNab act P₀ ψ → ∃ d : 𝓞 D.what₂.LL, d ∉ 𝔴.asIdeal ∧ d • x' ∈ S.lvlNab act P₀ ψ := by
  obtain ⟨-, hspan, hrat, hnab, hy, hinj⟩ := GlobalTheory.MtIn.lvlForm_adelic_basis _ _ _ _ _ S _ _ _ _ pres _ _ G₀ act tie P₀ ψ
  have hbij := (GlobalTheory.MtInRat.toGf_bij_ratIso D V P hg hU).1
  have hvals := GlobalTheory.T.adelicFormFunction_values_mem_coefficientLattice D V hV c S _ _ pres lam c0 pair del hmap hcoef hlev hint (lvlForm S act P₀ ψ x)
  have hF0 := ext_mem_span S act P₀ ψ pres x
  rw [hspan] at hF0
  have hT := hTS _ ((htype _).1 hF0)
  obtain ⟨eV, -, hce, -, hN, -⟩ := hcoef
  obtain ⟨u, hu, hu'⟩ : ∃ u : Bridge.Gf V → Formalism.AUTREP.GAf D.host.E V.rank,
      (∀ g, u (toGf P g) = g) ∧ ∀ h, toGf P (u h) = h :=
    ⟨Function.surjInv hbij.2, Function.leftInverse_surjInv hbij, Function.surjInv_eq hbij.2⟩
  have hval := fun Λ h1 h2 => tN_val c0 Λ Js s ϖ k h1 (fun g => pres.ext (lvlForm S act P₀ ψ x).1 (toGf P g)) h2
  have hv1 : ∀ g, ∃ v ∈ (⊤ : AddSubmonoid (VV D.what₂.LL lam)), pres.ext (lvlForm S act P₀ ψ x).1 (toGf P g) = c0 v :=
    fun g => (Set.mem_range.1 (hvals.1 (toGf P g))).imp fun v hv => ⟨trivial, hv.symm⟩
  obtain ⟨T, hTd⟩ : ∃ T : Formalism.AUTREP.GAf D.host.E V.rank → c.W,
      T = NG.tN (W := c.W) Js s ϖ k (fun g => pres.ext (lvlForm S act P₀ ψ x).1 (toGf P g)) := ⟨_, rfl⟩
  replace hT : T ∈ TS := by rw [hTd]; exact hT
  replace hval : ∀ Λ : Formalism.AUTREP.GAf D.host.E V.rank → AddSubmonoid (VV D.what₂.LL lam),
      (∀ g, ∀ y ∈ Formalism.AUTREP.tSet D.host.E V.rank s ϖ k, Λ (g * y) ≤ Λ g) →
      (∀ g, ∃ v ∈ Λ g, pres.ext (lvlForm S act P₀ ψ x).1 (toGf P g) = c0 v) →
      ∀ g, ∃ v ∈ Λ g, T g = c0 (((s.q : D.what₂.LL) ^ (k * (V.rank - 1)))⁻¹ • v) := by
    rw [hTd]; exact hval
  have hTu : (fun g => T (u (toGf P g))) = T := funext fun g => congrArg T (hu g)
  have hT' : (fun g => T (u (toGf P g))) ∈ TS := by rw [hTu]; exact hT
  have hcut := (htype (fun h => T (u h))).2 hT'
  obtain ⟨x', hx'⟩ := hrat _ hcut (fun a => by
    obtain ⟨v, -, hv⟩ := hval (fun _ => ⊤) (fun _ _ _ => le_rfl) hv1 (u (pres.y a))
    exact ⟨eV.symm _, (hce _).trans ((congrArg c0 (eV.apply_symm_apply _)).trans hv.symm)⟩)
  refine ⟨x', (funext fun g => (congrFun hx' (toGf P g)).symm).trans (hTu.trans hTd), fun w hw hx => ?_⟩
  obtain ⟨p, hp, hab, ⟨m, hq⟩, hts⟩ := GlobalTheory.TSetDenom.tSet_denominator D V.rank s ϖ k hϖ
  have hpw := hw p hp hab
  have hqw : ((s.q : ℕ) : 𝓞 D.what₂.LL) ∉ w.asIdeal := fun h => hpw (w.isPrime.mem_of_pow_mem m (by
    rwa [hq, Nat.cast_pow] at h))
  have hint' := hvals.2 ((hnab x).1 hx)
  obtain ⟨d, hd, hdm⟩ := clear_den S act P₀ ψ w x' (fun a => by
    obtain ⟨v, hvm, hv⟩ := hval
      (fun g => (Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabAtr (labLL D) lam (Bridge.hLat V (toGf P g)))).toAddSubmonoid)
      (fun g y hy => le_of_eq (congrArg Submodule.toAddSubmonoid (line₅ hV P hU lam w hpw g y (hts y hy))))
      (fun g => by
        obtain ⟨v, hv, e⟩ := hint' (toGf P g)
        exact ⟨v, ⟨1, (w.asIdeal.primeCompl (hp := w.isPrime)).one_mem, by rwa [one_smul]⟩, e⟩) (u (pres.y a))
    rw [hu'] at hvm
    obtain ⟨t, ht, htm⟩ := inv_smul_locP w _ (k * (V.rank - 1)) hqw hvm
    refine ⟨t, ht, ?_⟩
    have e1 : (lvlForm S act P₀ ψ x').1 a = eV.symm (((s.q : D.what₂.LL) ^ (k * (V.rank - 1)))⁻¹ • v) := by
      apply hinj
      exact (hy _ a).symm.trans ((congrFun hx' _).symm.trans
        (hv.trans ((hce _).trans (congrArg c0 (eV.apply_symm_apply _))).symm))
    rw [← hN a] at htm
    obtain ⟨z, hz, hze⟩ := htm
    have : t • (lvlForm S act P₀ ψ x').1 a = z := by
      apply eV.injective
      rw [e1, ← algebraMap_smul D.what₂.LL t, map_smul, LinearEquiv.apply_symm_apply, algebraMap_smul]
      exact hze.symm
    rw [this]; exact hz)
  exact ⟨d, hd, (hnab _).2 hdm⟩
end GlobalTheory.MtInHecke
