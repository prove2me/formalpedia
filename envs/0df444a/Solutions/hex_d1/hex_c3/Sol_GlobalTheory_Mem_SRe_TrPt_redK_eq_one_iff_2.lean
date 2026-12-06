-- Prove2me | solution 2 for GlobalTheory.Mem.SRe.TrPt.redK_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:25:32.581972+00:00
-- url     : https://prove2.me/submissions/69f0a0aa-1952-43e2-bfc6-f0503d3e4095

import Mathlib
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodAtOfFixRed
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElement
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_1d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateMaximalCompactMemParahoricLevel
import Definitions.hex_e5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteUnitarySelfDualFrameToBaseLatticeFra
import Definitions.hex_1f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubOneIffEntries
import Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CrdLatEqLatFrame
import Definitions.hex_23.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceCoverProd
import Definitions.hex_0d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRadicalSpanGMul
import Definitions.hex_e0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperLeftBlockEqOneIffOfFullRank
import Theorems.hex_e0.hex_5b.Thm_P2M_GlobalTheory_Mem_SRe_TrPt_castGA_mem__c19200ebcad0
import Theorems.hex_94.hex_a7.Thm_P2M_GlobalTheory_Mem_SRe_TrPt_finE_kap__7b4220c7c370
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_Mem_SRe_TrPt_upperLeftBlock_eq_one_iff_of_full_rank
import Theorems.hex_5d.hex_15.Thm_GlobalTheory_Mem_SRe_TrPt_rank_le_of
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_76.hex_43.Thm_Formalism_HermitianLatticeCounting_P_level_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_6f.hex_be.Thm_Formalism_L2_SG_Pf_RowDictPf_level_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_9f.hex_0f.Thm_GlobalTheory_ConjPlaceRed_redFn_conj_eq_one
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_77.hex_80.Thm_GlobalTheory_KgFrame_mem_Kg_iff_redFn
import Theorems.hex_d7.hex_e0.Thm_GlobalTheory_RedFrame_redFn_conj
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_3b.hex_7d.Thm_GlobalTheory_TypePrimesRadical_isRadical_span_g_mul
import Theorems.hex_97.hex_7e.Thm_GlobalTheory_TypeProductCover_place_cover_prod
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b9.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.TrPt
open Formalism.L2.SG.RowsJoinPinned (castGA)
variable {D : D7} {G' : Type} [Group G'] [Fintype G'] {Pl0 T : Type} {A : FamIn D.what₂.LL G' Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.Mem.SRe.TrPt
theorem _root_.solution (R : RealDat D A Ks) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D)
    (eR : G' ≃* G0g D.nd) (plg : (Σ k : Fin 2, D.nd.PlG k) ≃ R.Pg)
    (hplg : ∀ kv, ((plg kv : R.Pg) : Pl D.host.E) = D.naut.plGw kv.1 kv.2) (t : GA D (D.sp.Y 0))
    (hfr : IsFrame (finE (Yc D 0) t * R.βY 0) (Formalism.L2.Herm.crdLat (Yc D 0) (Yc D 0).L0))
    (k : X.B.I.Gf) (hk : k ∈ X.B.I.Kset) : redK R X h eR t k = 1 ↔ k ∈ X.B.I.Kg X.B.g := by
  unfold redK
  have e1 : ∀ x : G0 R.Pg D.R.r, eR (R.eG.symm x) = 1 ↔ x = 1 := fun x => by
    rw [MulEquiv.map_eq_one_iff, MulEquiv.map_eq_one_iff]
  refine (e1 _).trans ?_
  rw [finE_kap' X h t k]
  obtain ⟨hK, hKg⟩ := castGA_mem' h k X.B.g
  rw [hKg, X.g_eq]
  have hx := hK.1 hk
  have hrank := rank_le_of X h
  generalize (castGA h (1, k)).2 = x at hx ⊢
  have hin : ∀ PP ∈ R.Pg, ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := by
    intro PP hP
    have e := hplg (plg.symm ⟨PP, hP⟩)
    rw [Equiv.apply_symm_apply] at e
    have := Formalism.L2.SG.Pf.RowDictPf.level_mem X (plg.symm ⟨PP, hP⟩)
    rw [X.g_eq] at this
    rw [show PP = D.naut.plGw _ _ from e]
    exact this
  have hg : 1 ≤ D.host.g 0 * D.host.g 1 :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero)
  have hcore : x ∈ (Formalism.L2.SG.InstExistsPf.instOf D).Kg (D.host.g 0 * D.host.g 1) ↔
      ∀ PP ∈ R.Pg, Formalism.L2.DIV.redFn (finE (Yc D 0) t * R.βY 0) PP x.1 = 1 := by
    rw [GlobalTheory.KgFrame.mem_Kg_iff_redFn D _ x _ hfr hx hg (GlobalTheory.TypePrimesRadical.isRadical_span_g_mul D)]
    constructor
    · exact fun H PP hP => H PP (hin PP hP)
    · intro H PP hPP
      rcases GlobalTheory.TypeProductCover.place_cover_prod D R.Pg plg hplg PP hPP with h1 | ⟨PP', hP', hc⟩
      · exact H PP h1
      · exact GlobalTheory.ConjPlaceRed.redFn_conj_eq_one D _ x PP PP' hfr hx hc (H PP' hP')
  rw [hcore]
  constructor
  · intro H PP hP
    have h1 : Formalism.L2.DIV.upperLeftBlock (R.dat0 R.triv).hr (Formalism.L2.DIV.redFn (R.βY 0) PP
        (((finE (Yc D 0)) t)⁻¹ * kmatI x * (finE (Yc D 0)) t)) = 1 := congrFun H ⟨PP, hP⟩
    have := (upperLeftBlock_eq_one_iff_of_full_rank _ hrank _).1 h1
    rwa [GlobalTheory.RedFrame.redFn_conj] at this
  · intro H
    funext PP
    show Formalism.L2.DIV.upperLeftBlock (R.dat0 R.triv).hr (Formalism.L2.DIV.redFn (R.βY 0) PP.1
        (((finE (Yc D 0)) t)⁻¹ * kmatI x * (finE (Yc D 0)) t)) = 1
    refine (upperLeftBlock_eq_one_iff_of_full_rank _ hrank _).2 ?_
    rw [GlobalTheory.RedFrame.redFn_conj]
    exact H PP.1 PP.2
end GlobalTheory.Mem.SRe.TrPt
