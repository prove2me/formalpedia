-- Prove2me | Theorems.hex_1c.hex_5b.Thm_GlobalTheory_CompanionTheory_DiscreteSeries_stepVogan
-- name    : GlobalTheory.CompanionTheory.DiscreteSeries.stepVogan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:44:39.610383+00:00
-- url     : https://prove2.me/theorems/1c5b0793-a8db-5fda-98bc-83340a19e851
-- title:
--   Discrete Series: step Vogan
-- statement:
--   The Discrete Series construction uses the step Vogan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VoganMinimalTypeStatement.lean#L83-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VoganMinimalTypeStatement.lean#L83-L95

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_cf.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VoganMinimalTypeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiscreteSeries
open GlobalTheory.LowestKTypeDetermines

theorem GlobalTheory.CompanionTheory.DiscreteSeries.stepVogan : PositivityTheory.RgDs.Hilb.StepVogan := by sorry
