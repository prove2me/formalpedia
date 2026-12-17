-- Prove2me | Theorems.hex_0e.hex_a4.Thm_GlobalTheory_BotSmallDict_reads_sum
-- name    : GlobalTheory.BotSmallDict.reads_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:04:21.145812+00:00
-- url     : https://prove2.me/theorems/0ea45d18-75b7-57bc-afac-70452a9c560a
-- title:
--   Bot Small Dict: reads sum
-- statement:
--   The Bot Small Dict construction uses the reads sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleNonzeroConstantSecond.lean#L223-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleNonzeroConstantSecond.lean#L223-L230

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdemEmpty
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Definitions.hex_9d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicThetaReadsCurveThetaFunctionStatement
import Definitions.hex_7d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFinitePartMovesVacuumAsThetaModelStatement
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedThetaFunctionsReadOfMovedVacuumReadsStatement
import Definitions.hex_4a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorMinorProductOriginEqPeriodsJetStatement
import Definitions.hex_14.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlphaHFinIdlIncU
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleLevelFixesVector
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
import Definitions.hex_cd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharIntegrable
import Definitions.hex_f6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetsUnitVacuumEqUnitMulPeriodJets
import Definitions.hex_84.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetsUnitVacuumEqScaledThetaJets
import Definitions.hex_f4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSelfDualEColLatOne
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_7f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecMemThetaSpace
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharFiniteIdeleEqHeckeCharValueStatement
import Definitions.hex_a4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedVacuaRatioAlgebraicUnitEveryPrimeStatement
import Definitions.hex_f4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuCharConductorExponentsPosProdModulusStatement
import Definitions.hex_9d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridLocalTensorPlacesCoprimeTwoQDStatement
import Definitions.hex_52.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfCosetIndicatorModIdealIsSchwartzBruhatHalfStatement
import Definitions.hex_69.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIndicatorReadsNormPowerUnitVectorStatement
import Definitions.hex_4e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjIdealIndicatorUnitBlockTranslateReadsWeilOpeStatement
import Definitions.hex_c7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairSecondUnitBlockCosetRootOfUnityStatement
import Definitions.hex_98.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalLevelMovesStandardPairSupportToUnit
import Definitions.hex_d9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetIffMaximalLevelCongruentConjIdealStatement
import Definitions.hex_a2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleNonzeroConstantSecond
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_7e.hex_bf.Thm_GlobalTheory_AdTh_ShortSeries_reads_sum
import Theorems.hex_66.hex_27.Thm_GlobalTheory_AdTh_SplitClass_reads_sum
import Theorems.hex_ab.hex_95.Thm_GlobalTheory_NormExact_ReadEx_reads_sum
import Theorems.hex_de.hex_56.Thm_GlobalTheory_NormRatio_SphCoset_reads_sum
import Theorems.hex_60.hex_b5.Thm_GlobalTheory_SkewLevel_reads_sum
import Theorems.hex_41.hex_ba.Thm_GlobalTheory_SplitVacMove_reads_sum
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory.BotSmallDict GlobalTheory.NormExact
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.BotSmallDict
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.RowVacScalar (detIdl idemAt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (stdSnd)
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {δ t0 : ℂ}

theorem GlobalTheory.BotSmallDict.reads_sum {a d : ℕ} {hS : S.rank = a} {hT : T.rank = d} {ι : Type} (R : Finset ι) {G : ι → VC D a d → ℂ}
    {f : ι → WO S T → ℂ} {G₀ : VC D a d → ℂ} {f₀ : WO S T → ℂ} (h₀ : Reads ψ θ hS hT ⊤ δ 1 G₀ f₀)
    (h : ∀ r ∈ R, Reads ψ θ hS hT ⊤ δ 1 (G r) (f r)) : Reads ψ θ hS hT ⊤ δ 1 (∑ r ∈ R, G r) (∑ r ∈ R, f r) := by sorry
