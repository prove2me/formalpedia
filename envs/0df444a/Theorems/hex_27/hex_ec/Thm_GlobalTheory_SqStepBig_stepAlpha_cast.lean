-- Prove2me | Theorems.hex_27.hex_ec.Thm_GlobalTheory_SqStepBig_stepAlpha_cast
-- name    : GlobalTheory.SqStepBig.stepAlpha_cast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:09:57.449894+00:00
-- url     : https://prove2.me/theorems/27ec2632-79ca-593f-b4cf-5fb4554681d2
-- title:
--   Sq Step Big: step Alpha cast
-- statement:
--   The Sq Step Big construction uses the step Alpha cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageTriangleFactorStepFirst.lean#L185-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageTriangleFactorStepFirst.lean#L185-L194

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
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_9c.hex_7b.Thm_GlobalTheory_GoodFock_Killed_om
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.SqStepBig.stepAlpha_cast {e₁ e₂ s : ℤˣ} (h : StepAlpha σ e₁ e₂ s) (B : Base F E) {a b a' e : ℕ} (hab : a = b + 2)
    (he : a = a' + 2 * e) (Γ : Geo σ a a') (Γ₁ : Geo σ b a') (H : Plane E a b) (H' : Plane E (a + a') (b + a'))
    (R : RealMaps F a a') (R₁ : RealMaps F b a') (h1 : Γ₁.V' = Γ.V') (h2 : Γ.q = 0) (h3 : Γ₁.q = 0) (h4 : Γ₁.p + 1 = Γ.p)
    (h5 : H.IsAdapted σ B Γ.V Γ₁.V 0 (b + 1)) (h6 : H'.IsAdapted σ B Γ.W Γ₁.W 0 (b + 1)) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B Γ X om om' R Rf → IsMatched B Γ₁ X om₁ om₁' R₁ Rf₁ →
      ∀ c c₁, IsConst B Γ X om om' R Rf c → IsConst B Γ₁ X om₁ om₁' R₁ Rf₁ c₁ →
        c = C * stepFac B X e₁ e₂ s H.𝔟 H'.𝔟 (1 - (e : ℤ)) * charL X.ν (X.S₀ : Set (Pl F)) (e : ℂ) * c₁ := by sorry
