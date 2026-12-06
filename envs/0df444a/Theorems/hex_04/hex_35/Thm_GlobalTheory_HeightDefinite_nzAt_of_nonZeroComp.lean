-- Prove2me | Theorems.hex_04.hex_35.Thm_GlobalTheory_HeightDefinite_nzAt_of_nonZeroComp
-- name    : GlobalTheory.HeightDefinite.nzAt_of_nonZeroComp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:26:49.727963+00:00
-- url     : https://prove2.me/theorems/0435b8b2-9272-5082-a947-70ebc4d373fd
-- title:
--   Height Definite: nz At of non Zero Comp
-- statement:
--   The Height Definite construction uses the nz At of non Zero Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HeightInequalityDefiniteLiftIndex.lean#L152-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HeightInequalityDefiniteLiftIndex.lean#L152-L163

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_fa.hex_35.Def_Formalism_LocalToGlobal_ProjectiveLattices_ProdInLatPf
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LawBddDataOf
import Definitions.hex_ad.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeightZZeroEqTwoSmulSubSelf
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_c7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExtendByZeroConstMul
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_ca.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCBaseValAtCx
import Definitions.hex_d2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapDivFinStLocDataOf
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NotGoodConj
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormConjugatePointsEqPointwise
import Definitions.hex_1b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousAlongEmbeddingFamilies
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupBddAndSupREqSupN
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsReadingDensKNrmTieU
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RamOverZRealPos
import Definitions.hex_5e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndependentDifferentialsRatiosOfTrdegValues
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrdTiesOfPins
import Definitions.hex_b4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LengthsAtPrimesLeFunctionFieldDataOfCurveStatement
import Definitions.hex_16.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ChosenFormsRestrictBasisFunctionField
import Definitions.hex_1c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeightInequalityDefiniteLiftIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HeightDefinite
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)

theorem GlobalTheory.HeightDefinite.nzAt_of_nonZeroComp (hT : GenFromTest (T.Q.Xo j) T.Q.c hG) (hV : GenValInjSt h j hG)
    (hC : CompSplitSt h j hG) {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (hB : BigAt h j hj hG G) {u : WeightFamilies.Wt D j}
    (F : (recB h.toLawsCore).Cusp j u) (hF : (recPlus h j hj).NonZeroComp u F) : NZAt hG (F : T.R j) := by sorry
