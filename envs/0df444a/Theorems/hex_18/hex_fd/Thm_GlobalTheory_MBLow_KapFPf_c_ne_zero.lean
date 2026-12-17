-- Prove2me | Theorems.hex_18.hex_fd.Thm_GlobalTheory_MBLow_KapFPf_c_ne_zero
-- name    : GlobalTheory.MBLow.KapFPf.c_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:48:19.559591+00:00
-- url     : https://prove2.me/theorems/18fdeedd-fc82-5ab8-baa4-73359abf1598
-- title:
--   Kap FPf: c ne zero
-- statement:
--   The Kap FPf construction uses the c ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUniformisedFourierFrameAbsOne.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUniformisedFourierFrameAbsOne.lean#L50-L57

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

theorem GlobalTheory.MBLow.KapFPf.c_ne_zero : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V],
    IsAdicComplete (IsLocalRing.maximalIdeal V) V → ∀ (D : DegData V (IsLocalRing.maximalIdeal V))
    (x : KeyIn (FractionRing V)) (G : Over (Sp V)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G →
    ∀ (U : Unif (IsLocalRing.maximalIdeal V) D x.P G) (w₀ : GlobalTheory.UT.W0 U.toUnifPre), GlobalTheory.UT.NormW U.toUnifPre w₀ x.rig →
    ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
      [Algebra (FractionRing V) C], CExt V (IsLocalRing.maximalIdeal V) C →
    ∀ (N : NumD C) (ν : NumOf D.toPre C N) (th : GlobalTheory.UT.SecA x.P C 1) (ϑ : Fam D.toPre C 1) (c : C),
      IsPolAVSectionInverseImage x.P (TFK (R := V) C) x.th th → U.ExpandsF C 1 w₀ th ϑ → ν.FamV ϑ (c • N.vth) → c ≠ 0 := by sorry
