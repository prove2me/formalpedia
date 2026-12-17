-- Prove2me | solution 1 for GlobalTheory.ShareOn.archOne_of_run
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:15:17.805357+00:00
-- url     : https://prove2.me/submissions/49ea1d22-47e8-47ae-98fc-d1ee93b0b56d

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_49.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ThetaArchimedeanDataIndefiniteModels
import Definitions.hex_ae.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdmissibleThetaLatticeGenerators
import Definitions.hex_7f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsScalarWeightAuxiliaryFormOfRunConditions
import Definitions.hex_43.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndexBoundJoin
import Definitions.hex_e8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAlgIndependentCoeffsFlatDatum
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunWeightDom
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ValAtAlgebraMap
import Definitions.hex_da.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesDefiniteLiftIndex
import Definitions.hex_17.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsThresholdRunHolds
import Definitions.hex_41.hex_48.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecordSubFour
import Definitions.hex_a2.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RunNumericalConditionsOfIndexBoundBeyondThreshol
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ParametersOkOfLaws
import Definitions.hex_03.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSmallIffOpo
import Definitions.hex_3f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsRec
import Definitions.hex_a5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunNumericalConditionsHoldAlongFamilyStatement
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunWeightArch
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_51.hex_fd.Thm_Formalism_FourierDecayAlt_P_Fr3_zc
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d2.hex_42.Thm_GlobalTheory_EtaBoundForm_exists_etaOK
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_48.hex_f3.Thm_GlobalTheory_GenericFlat_exists_generic_flatAt
import Theorems.hex_19.hex_a1.Thm_GlobalTheory_InputsAtRecord_genOK_refill
import Theorems.hex_bd.hex_c4.Thm_GlobalTheory_RunJoin_archAt_of_run
import Theorems.hex_60.hex_70.Thm_GlobalTheory_RunJoin_exists_genOK
import Theorems.hex_89.hex_fa.Thm_GlobalTheory_RunJoin_genOK_refill
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open GlobalTheory.RunJoin
open GlobalTheory GlobalTheory.ShareOn
namespace GlobalTheory.ShareOn
theorem _root_.solution (D : D7) (T : Top D) (h : LawsP T) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D)
    (p j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ)
    (nus : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO) → ℝ)
    (hpar : ParOK T EX p j) (hpg : PageOK large₂ (recPJ h j hj) H C2 A2 CT ka wL wF Tn nP nW h0)
    (hC : HypC large₂ (recPJ h j hj) H C2 A2 7 0 CT (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) ka wL wF Tn nP nW h0 nus)
    (hjm : j < D.R.m) :
    ∀ k : (T.U j T.σ₀).Comp, ArchOne ((T.U j T.σ₀).X k) (GlobalTheory.Shares.laR T j wL k) (GlobalTheory.Shares.laR T j wF k) Tn := by
  obtain ⟨G, hG⟩ := GlobalTheory.RunJoin.exists_genOK D T h hinj EX p j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hpar.orient hpg
  obtain ⟨i, et, he⟩ := GlobalTheory.EtaBoundForm.exists_etaOK D T h j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hpg hjm
  let G' := FamilyHypotheses.refill G G.del G.th' G.rz G.alz G.th0 G.zc G.rq G.th i et
  have hG' : GenOK h j hj large₂ G' _ _ := genOK_refill h j hj large₂ G _ _ hG G.del G.th' G.rz G.alz G.th0 G.zc G.rq G.th i et
  obtain ⟨A⟩ := GlobalTheory.RunJoin.archAt_of_run D T h j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 EX p _ nus hpar hpg hC hjm G' hG' he
  obtain ⟨t, -, ⟨Fl⟩⟩ := GlobalTheory.GenericFlat.exists_generic_flatAt D T h j hj _ wL wF G'.w Tn _ A
  intro k
  exact ⟨A.Xa k, A.hL k, A.hF k, A.hT k, A.mar k, ⟨Fl.Fl k⟩⟩
end GlobalTheory.ShareOn
