-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.Mv.pkT_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T05:59:27.474035+00:00
-- url     : https://prove2.me/submissions/238c27bf-6b99-4c28-836e-3d05bf23d891

import Mathlib
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Definitions.hex_e9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChainComparisonTransferOtherLaterStagesStatement
import Definitions.hex_7b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HdTr
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsCompatibleOtherLaterStagesOfSameChoicesStatement
import Definitions.hex_4c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeRepresentativesPartsOtherLaterStagesStatement
import Definitions.hex_55.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowBasisCongruenceLengthsOtherLaterStagesStatement
import Definitions.hex_7e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovedRowLiftDataToFittingStages
import Theorems.hex_02.hex_20.Thm_GlobalTheory_Mem_R3_Rw_Mv_fixTup_same
import Theorems.hex_bf.hex_c8.Thm_GlobalTheory_Mem_R3_Rw_Mv_dall_tr
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_T_chainComparison_transfer_otherLaterStages
import Theorems.hex_ad.hex_d3.Thm_GlobalTheory_T_liftsCompatible_otherLaterStages_of_sameChoices
import Theorems.hex_f0.hex_e7.Thm_GlobalTheory_T_rowBasis_congruenceLengths_other_later_stages
import Theorems.hex_1a.hex_95.Thm_GlobalTheory_T_typeRepresentativesParts_otherLaterStages


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.Mv
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {px : PreX B.toPre} {I : ColIn B px} {hX : B.fields.Ok}
  {T : TwDat B} {Wt : Set B.places.Pl}
variable (s : SameGrp a b) (z : Dat a.st I hX T Wt)
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T₀ : Type} {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
variable {A3 : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T₀ a.D.R.m} {R : RealDat3 a.D A3 Ks} (F : Face3 a.D A3) (y : Hd R.toRealDat)
  (y' : HdB b R.toRealDat)
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.R3.Rw.Mv
theorem _root_.solution (hs : Same b y y') {mA : Bool → a.D.what₂.Tup → Mat1 a.D.what₂.LL G} {p : PkD a.D G} (t : PkT F y mA p) :
    letI := alg b iK
    ∃ t' : PkT (R := real3 b R) (face3 b F) (hd3 b y y') (mCp b mA) (pCp b p),
      HEq t'.tA t.tA ∧ HEq t'.rep t.rep ∧ (∀ c, HEq (t'.ch c).jE (t.ch c).jE) ∧ (∀ c, HEq (t'.ch c).jM (t.ch c).jM) ∧
        (∀ c, HEq (t'.ch c).jX (t.ch c).jX) ∧ HEq t'.lf.eW t.lf.eW ∧ HEq t'.lf.jMt t.lf.jMt := by
  letI := alg b iK
  have hs' := fixTup_same b hs
  have h1 := (GlobalTheory.T.typeRepresentativesParts_otherLaterStages B C a b G Pl0 T₀ Ks A3.A R.toRealDat F.lv2 y _ hs').1 p.Φ t.rep t.reps
  have h2 := fun c => GlobalTheory.T.chainComparison_transfer_otherLaterStages B C a b G Pl0 T₀ Ks A3.A R.toRealDat F.lv2 y _ hs' c p.Φ t.rep
    ((by with_unfolding_all exact ((fun μ => (p.sA c μ).A) :))) ((by with_unfolding_all exact ((p.ch c) :))) ((by with_unfolding_all exact ((fun u x => ((t.tA c (y.tup u)).cast (t.hA c u)).j x) :))) ((by with_unfolding_all exact ((t.ch c) :)))
    ((by with_unfolding_all exact ((fun u x => ((t.tA c (y.tup u)).cast (t.hA c u)).j x) :)))
    ((by with_unfolding_all exact ((HEq.refl (fun u x => ((t.tA c (y.tup u)).cast (t.hA c u)).j x)) :)))
  obtain ⟨l, hl1, hl2⟩ := GlobalTheory.T.liftsCompatible_otherLaterStages_of_sameChoices B C a b G Pl0 T₀ Ks A3.A R.toRealDat F.lv2 y _ hs' p.Φ t.rep
    ((by with_unfolding_all exact ((fun μ j => (p.sL μ j).A) :))) ((by with_unfolding_all exact (p.lf :)))
    ((by with_unfolding_all exact ((fun (i : Fin a.D.R.m) u x => ((p.tL (y.tup u) ((i : ℕ) + 1)).cast (t.hL i u)).j x) :))) ((by with_unfolding_all exact (t.lf :)))
    ((by with_unfolding_all exact ((fun (i : Fin a.D.R.m) u x => ((p.tL (y.tup u) ((i : ℕ) + 1)).cast (t.hL i u)).j x) :)))
    ((by with_unfolding_all exact ((HEq.refl (fun (i : Fin a.D.R.m) u x => ((p.tL (y.tup u) ((i : ℕ) + 1)).cast (t.hL i u)).j x)) :)))
  have h4 := (GlobalTheory.T.rowBasis_congruenceLengths_other_later_stages B C a b G Pl0 I0 T₀ Ks A3 R F).2 y (hd3 b y y') true (p.ch true).EE (t.ch true).jE
    ((by with_unfolding_all exact ((h2 true).choose.jE :))) p.nR p.cR p.Xo ((by with_unfolding_all exact ((h2 true).choose_spec.1 :))) t.rr
  refine ⟨{ rep := (by with_unfolding_all exact (t.rep :))
            reps := (by with_unfolding_all exact (h1 :))
            tA := (by with_unfolding_all exact (t.tA :))
            lawsA := (by with_unfolding_all exact (t.lawsA :))
            lawsL := (by with_unfolding_all exact (t.lawsL :))
            hA := (by with_unfolding_all exact (t.hA :))
            hL := (by with_unfolding_all exact (t.hL :))
            ch := fun c => (by with_unfolding_all exact ((h2 c).choose :))
            lf := (by with_unfolding_all exact (l :))
            dall := (by with_unfolding_all exact ((dall_tr b F t.dall) :))
            rr := (by with_unfolding_all exact (h4 :)) }, ?_, ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_⟩
  · exact (by with_unfolding_all exact ((HEq.refl t.tA) :))
  · exact (by with_unfolding_all exact ((HEq.refl t.rep) :))
  · exact (by with_unfolding_all exact ((h2 c).choose_spec.1 :))
  · exact (by with_unfolding_all exact ((h2 c).choose_spec.2.1 :))
  · exact (by with_unfolding_all exact ((h2 c).choose_spec.2.2 :))
  · exact (by with_unfolding_all exact (hl1 :))
  · exact (by with_unfolding_all exact (hl2 :))
end GlobalTheory.Mem.R3.Rw.Mv
