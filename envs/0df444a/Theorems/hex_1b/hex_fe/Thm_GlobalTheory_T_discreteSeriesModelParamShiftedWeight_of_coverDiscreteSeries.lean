-- Prove2me | Theorems.hex_1b.hex_fe.Thm_GlobalTheory_T_discreteSeriesModelParamShiftedWeight_of_coverDiscreteSeries
-- name    : GlobalTheory.T.discreteSeriesModelParamShiftedWeight_of_coverDiscreteSeries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:04:13.785377+00:00
-- url     : https://prove2.me/theorems/1bfea6c7-5b92-5797-ad50-c39e5135b43b
-- title:
--   T: discrete Series Model Param Shifted Weight of cover Discrete Series
-- statement:
--   The T construction uses the discrete Series Model Param Shifted Weight of cover Discrete Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesModelParamShiftedWeightOfCoverDiscStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesModelParamShiftedWeightOfCoverDiscStatement.lean#L18-L19

import Mathlib
import Definitions.hex_90.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelParamShiftedWeightOfCoverDisc
import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_e0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelParamShiftedWeightOfCoverDiscStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.discreteSeriesModelParamShiftedWeight_of_coverDiscreteSeries : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix.ModelsAreCoverSeries D → DirectBridge D := by sorry
