-- Prove2me | Theorems.hex_07.hex_46.Thm_GlobalTheory_MBLow_KapFPf_level_labels
-- name    : GlobalTheory.MBLow.KapFPf.level_labels
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:48:30.450481+00:00
-- url     : https://prove2.me/theorems/0746aab0-229c-56a9-9f7b-024ff94e1419
-- title:
--   Kap FPf: level labels
-- statement:
--   The Kap FPf construction uses the level labels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUniformisedFourierFrameAbsOne.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUniformisedFourierFrameAbsOne.lean#L59-L68

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_cb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBaseStatement
import Definitions.hex_c9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationGenericFibreCartesianToModelBundleStatement
import Definitions.hex_fe.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyRuleComplexExistenceJetsKeyValueStatement
import Definitions.hex_fe.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedLieBasisTorusExtensionModelStatement
import Definitions.hex_e2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanExistenceOfComplexIsomorphicFieldStatement
import Definitions.hex_28.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleLieBasisChangeUnitFactorStatement
import Definitions.hex_e1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumBaseChangeThetaJetsStatement
import Definitions.hex_9b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianKeyValueNormOneStatement
import Definitions.hex_44.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTranslateTermsJetsBoundedStatement
import Definitions.hex_75.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationValuesNormsEqUniformizerZpowStatement
import Definitions.hex_1a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorSectionValueEqExpansionSumStatement
import Definitions.hex_1e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricThetaTranslatesExpandSeriesFamiliesStatement
import Definitions.hex_90.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralFormParameterOfDiscreteNormsStatement
import Definitions.hex_24.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelAlgClosedCharZeroStatement
import Definitions.hex_90.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSymplecticLabelsOfLevelStructureStatement
import Definitions.hex_3e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleScaleSectionPowEightStatement
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianKeyValueAdaptedVectorsFieldIsoStatement
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationValuesTransportFieldIsoStatement
import Definitions.hex_d0.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataValuesIsoTransportFormsLevelsFamStatement
import Definitions.hex_ae.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueGenericFibreDualNumberPointOfModelStatement
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyRuleConstantAlongDeformationOfClausesStatement
import Definitions.hex_47.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericThetaExpansionScalarNeZeroStatement
import Definitions.hex_49.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureBaseChangeLabelsTorsionStatement
import Definitions.hex_a8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtDualNumberTermValueSmulStatement
import Definitions.hex_8a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueEqAtFirstOrderOfTangentsStatement
import Definitions.hex_5d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesDeformationOfBoundedLatticeSeriesStatement
import Definitions.hex_ad.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUniformisedFourierFrameAbsOne
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.KapFPf

theorem GlobalTheory.MBLow.KapFPf.level_labels : ∀ (K C : Type) [Field K] [Field C] [IsAlgClosed C] (f : K →+* C) (P : PolAV (Sp K))
    (P' : PolAV (Sp C)) (io : (Over.mk (spMap f) ⟶ P.A) ≃* (baseOver (Sp C) ⟶ P'.A)),
    (∀ (k : ℕ) a b (z : Γ(Sp C, ⊤)ˣ), WeilIs P'.A P'.L k (io a) (io b) z → WeilIs P.A P.L k a b z) →
    ∀ (g k : ℕ) (hg : P'.g = g) (ζ : Cˣ) (lev : Out.Level P' k (unitOn ζ)), 2 ≤ k →
      IsPrimitiveRoot ζ k ∧
      (∀ a b, io.symm (levelPoint lev hg (a + b)) = io.symm (levelPoint lev hg a) * io.symm (levelPoint lev hg b)) ∧
      Function.Injective (fun a => io.symm (levelPoint lev hg a)) ∧
      (∀ z : Over.mk (spMap f) ⟶ P.A, z ^ k = 1 → ∃ a, io.symm (levelPoint lev hg a) = z) ∧
      ∀ i j, WeilIs P.A P.L k (io.symm (levelPoint lev hg (Pi.single i 1))) (io.symm (levelPoint lev hg (Pi.single j 1)))
        (unitOn (ζ ^ stdSymp g i j)) := by sorry
