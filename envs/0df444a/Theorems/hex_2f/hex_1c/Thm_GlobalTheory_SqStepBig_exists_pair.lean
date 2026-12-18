-- Prove2me | Theorems.hex_2f.hex_1c.Thm_GlobalTheory_SqStepBig_exists_pair
-- name    : GlobalTheory.SqStepBig.exists_pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:09:53.575815+00:00
-- url     : https://prove2.me/theorems/2f1cb8c3-159b-5e38-a9f8-56f7e523a36f
-- title:
--   Sq Step Big: exists pair
-- statement:
--   The Sq Step Big construction uses the exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageTriangleFactorStepFirst.lean#L149-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageTriangleFactorStepFirst.lean#L149-L158

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DownRight
import Definitions.hex_13.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStepFactorRatioUnitGaussSumQuotientStatement
import Definitions.hex_79.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialHeckeLFunctionSquareEqPrimitiveStatement
import Definitions.hex_b1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorOfStageTriangleStatement
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpaceStatement
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplitStatement
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_5f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealEmbeddingsSharedBaseTowerStage
import Definitions.hex_46.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageFitFactorStatement
import Definitions.hex_f8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapsTripleCoherence
import Definitions.hex_b7.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapsTwoTriplesAgreeStatement
import Definitions.hex_13.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedHyperbolicPlaneRescaleRebasis
import Definitions.hex_82.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualOrientedModelConjugateHermitianStatement
import Definitions.hex_c5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualOrientedModelScaledSkewHermitian
import Definitions.hex_32.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureRigidificationsStatement
import Definitions.hex_af.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuRatioValuesRootsOfUnity
import Definitions.hex_e5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepFirst
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_67.hex_85.Thm_Formalism_HermitianLattices_Ext_L3_Cell_exists_pair
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_bc.hex_1c.Thm_GlobalTheory_DefLift_BilFischer_exists_pair
import Theorems.hex_17.hex_33.Thm_GlobalTheory_HeckeSplitAll_exists_pair
import Theorems.hex_40.hex_98.Thm_GlobalTheory_HypPairLat_exists_pair
import Theorems.hex_ab.hex_08.Thm_GlobalTheory_LevCover_exists_pair
import Theorems.hex_67.hex_a5.Thm_GlobalTheory_MultiplierNorm_exists_pair
import Theorems.hex_5f.hex_f1.Thm_GlobalTheory_SchrFixUniq_exists_pair
import Theorems.hex_73.hex_fb.Thm_GlobalTheory_ThetaAlgebraic_exists_pair
import Theorems.hex_d1.hex_4b.Thm_GlobalTheory_TraceCorrection_exists_pair
import Theorems.hex_b9.hex_9c.Thm_GlobalTheory_VolumeRatioTypings_exists_pair
import Theorems.hex_52.hex_d1.Thm_GlobalTheory_ZM_GraphMor_exists_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SqStepBig
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LFun
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.SqStepBig.exists_pair (hP : GlobalTheory.FunPr.Hypotheses₂) (hK : ThetaIntegralsAgree) (hM : LocalMatching) {B : Base F E} {a a' : ℕ}
    {Γ : Geo σ a a'} {Xa Xb : Chars F E} {oa oa' ob ob'} (ha : IsTriple B Γ Xa oa oa') (hb : IsTriple B Γ Xb ob ob') :
    ∃ R Ra Rb ca cb, IsMatched B Γ Xa oa oa' R Ra ∧ IsMatched B Γ Xb ob ob' R Rb ∧ IsConst B Γ Xa oa oa' R Ra ca ∧
      IsConst B Γ Xb ob ob' R Rb cb ∧ cb ≠ 0 := by sorry
