-- Prove2me | Theorems.hex_2b.hex_23.Thm_GlobalTheory_Amp_YMeas_measurableSet_GG
-- name    : GlobalTheory.Amp.YMeas.measurableSet_GG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:36:46.70591+00:00
-- url     : https://prove2.me/theorems/2b232728-fbbc-5ffd-8053-c1bb84c71ddb
-- title:
--   YMeas: measurable Set GG
-- statement:
--   The YMeas construction uses the measurable Set GG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableFlagGramNumberNormalizedIndicator.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableFlagGramNumberNormalizedIndicator.lean#L59-L62

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_13.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoSidedSizeFunctionPosInvariantContinuous
import Definitions.hex_77.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableStarProjectionKerMatrix
import Definitions.hex_9f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagGramNumberNormalizedIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YMeas

theorem GlobalTheory.Amp.YMeas.measurableSet_GG (k r : ℕ) : MeasurableSet {x : Mt k r | Matrix.of x ∈ GG k r} := by sorry
