-- Prove2me | solution 1 for GlobalTheory.Fam.AdaptSplit.primAt_of_lines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:28:26.518348+00:00
-- url     : https://prove2.me/submissions/bb68793e-47da-4d38-80dc-4aeb5ab56295

import Mathlib
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_b5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfJacFrame
import Definitions.hex_30.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfSplitW
import Definitions.hex_6f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SliceColMem
import Definitions.hex_b5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineMemLatVIff
import Definitions.hex_61.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsJacFramePairing
import Definitions.hex_b8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumPrStar
import Definitions.hex_fe.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BeszPairings
import Definitions.hex_ff.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselCharacterLocalElementEqSimpleEntrySum
import Definitions.hex_18.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointWeilCharConductorOneOfUnits
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsNormalFr
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_ad.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalComponentMeasureScalar
import Theorems.hex_a9.hex_f8.Thm_GlobalTheory_Fam_AdaptSplit_psiE_triv_iff
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_92.hex_8b.Thm_Formalism_NG_IdemLiftAlt_mul_mem_right
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_34.hex_69.Thm_GlobalTheory_FinPl_FrameLat_e_mem_intAt
import Theorems.hex_1d.hex_a5.Thm_GlobalTheory_FinPl_FrameLat_latV_supp
import Theorems.hex_76.hex_3c.Thm_GlobalTheory_FinPl_FrameLat_sum_mem_idAt
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_FinPl_GlobImage_latV_supp
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_22.hex_01.Thm_GlobalTheory_IwaPlace_mulVec_mem_idAt
import Theorems.hex_86.hex_f6.Thm_GlobalTheory_JacMono_conj_intAt
import Theorems.hex_b2.hex_5f.Thm_GlobalTheory_JacMono_mulVec_colMul
import Theorems.hex_c4.hex_1f.Thm_P2M_GlobalTheory_IwaDecomp_intAt_mul__101017fdb080
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.AdaptSplit
open GlobalTheory.FinPl (latV MonoAt PrimAt ColsAt idAt intAt colMul Lat SplitPt)
open GlobalTheory.FinPl.FrameLat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (q : SplitPt D k)
namespace GlobalTheory.Fam.AdaptSplit
theorem _root_.solution (hU : q.UnitAA) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S S₀ : HSp D} {ρ : ℕ}
    (d : HypDec S S₀ ρ) (L : Lat S)
    (h : ∀ (i : Fin ρ), ∀ a ∈ idAt D (· = q.v), colMul d.jX i a ∈ latV S L (· = q.v) ↔ a ∈ intAt D (· = q.v)) :
    PrimAt ψ d L q.v := by
  intro i j _ s hs
  rw [psiE_triv_iff q hU hψ hs]
  constructor
  · intro H
    have hε : q.e + cA D q.e ∈ intAt D (· = q.v) :=
      ⟨sum_mem_idAt q, by
        rw [RingHom.map_add]
        exact add_mem (e_mem_intAt q).2 (GlobalTheory.JacMono.conj_intAt q (e_mem_intAt q)).2⟩
    have h1 := (h i _ (Ideal.mul_mem_right _ _ hs)).1 (H _ ((h j _ hε.1).2 hε))
    rwa [mul_comm, (idem_iff q s).1 hs] at h1
  · intro H a ha
    have h1 : a ∈ idAt D (· = q.v) := by
      have h2 := GlobalTheory.IwaPlace.mulVec_mem_idAt d.pX (latV_supp ha) j
      rwa [GlobalTheory.JacMono.mulVec_colMul, d.pX_jX, GlobalTheory.FinPl.colMul, Matrix.one_apply_eq, mul_one] at h2
    exact (h i _ (Ideal.mul_mem_right _ _ hs)).2 (GlobalTheory.IwaDecomp.intAt_mul' H ((h j a h1).1 ha))
end GlobalTheory.Fam.AdaptSplit
