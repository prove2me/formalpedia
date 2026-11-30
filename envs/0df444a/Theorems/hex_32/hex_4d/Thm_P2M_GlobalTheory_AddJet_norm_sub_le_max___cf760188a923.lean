-- Prove2me | Theorems.hex_32.hex_4d.Thm_P2M_GlobalTheory_AddJet_norm_sub_le_max___cf760188a923
-- name    : P2M_GlobalTheory_AddJet_norm_sub_le_max___cf760188a923
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:05:16.867784+00:00
-- url     : https://prove2.me/theorems/324d952d-80a9-56f3-bcbe-dcef9d5629e1
-- title:
--   P2 M Global Theory Add Jet norm sub le max   cf760188a923: P2 M Global Theory Add Jet norm sub le max   cf760188a923
-- statement:
--   The P2 M Global Theory Add Jet norm sub le max   cf760188a923 construction uses the P2 M Global Theory Add Jet norm sub le max   cf760188a923 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AddCoordExponentIntegralJetsUnramified.lean#L272-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AddCoordExponentIntegralJetsUnramified.lean#L272-L274

import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_da.hex_2b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstFirstCoboundaryThree
import Definitions.hex_b1.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExponentialSpecification
import Definitions.hex_fc.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExistsUnitFactorizationBounded
import Definitions.hex_2a.hex_91.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstZeroOfConstantCoeff
import Definitions.hex_9a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AddCoordExponentIntegralJetsUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
noncomputable section
open GlobalTheory GlobalTheory.AddJet
open MvPowerSeries Formalism.L2.KerInert.Jet Formalism.L2.Th1.D.Pair
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 cob)
open Formalism.L2.Th1.D (expF IsMul addC)
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
omit [CharZero K]

theorem P2M_GlobalTheory_AddJet_norm_sub_le_max___cf760188a923 (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by sorry

alias «GlobalTheory».«AddJet».«norm_sub_le_max''» := P2M_GlobalTheory_AddJet_norm_sub_le_max___cf760188a923
