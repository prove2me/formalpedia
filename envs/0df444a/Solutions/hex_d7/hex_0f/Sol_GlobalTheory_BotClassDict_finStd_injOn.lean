-- Prove2me | solution 1 for GlobalTheory.BotClassDict.finStd_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:48:19.66248+00:00
-- url     : https://prove2.me/submissions/11de8a50-481a-423f-87be-29e328091778

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegralFundamentalDomainEqSumDoubleCoset
import Definitions.hex_73.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTowerConstantsDifferByFactor
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_7f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsFiniteStabilisers
import Definitions.hex_b9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRightOfMem
import Definitions.hex_c6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassSignature
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Theorems.hex_e4.hex_56.Thm_GlobalTheory_BotClassDict_finQ_inclR
import Theorems.hex_a7.hex_e0.Thm_GlobalTheory_BotClassDict_finStd_apply
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_NormSum_inc_inj
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.BotClassDict
open GlobalTheory.BotFormula
variable {D : D7}
namespace GlobalTheory.BotClassDict
theorem _root_.solution (V : HSp D) (hG : V.gram = 1) {γ γ' : Formalism.L2.Theta.GA D V} (hγ : γ ∈ GQ V) (hγ' : γ' ∈ GQ V)
    (h : finStd V hG γ = finStd V hG γ') : γ = γ' := by
  obtain ⟨z, -, e⟩ := hγ
  obtain ⟨z', -, e'⟩ := hγ'
  have e1 : matHom V γ = Formalism.UG.bc (inclR (F := D.host.F) (AF D.host.F)) z := e.symm
  have e2 : matHom V γ' = Formalism.UG.bc (inclR (F := D.host.F) (AF D.host.F)) z' := e'.symm
  have hz : z = z' := by
    refine Units.ext (Matrix.ext fun i j => GlobalTheory.NormSum.inc_inj D ?_)
    have h1 : (finStd V hG γ).1.1 i j = (finStd V hG γ').1.1 i j := by rw [h]
    rw [finStd_apply, finStd_apply, e1, e2] at h1
    exact (finQ_inclR _).symm.trans (h1.trans (finQ_inclR _))
  exact Subtype.ext (e1.trans (hz ▸ e2.symm))
end GlobalTheory.BotClassDict
