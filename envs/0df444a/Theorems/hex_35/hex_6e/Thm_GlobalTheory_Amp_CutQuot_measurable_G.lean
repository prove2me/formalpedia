-- Prove2me | Theorems.hex_35.hex_6e.Thm_GlobalTheory_Amp_CutQuot_measurable_G
-- name    : GlobalTheory.Amp.CutQuot.measurable_G
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:20:21.937743+00:00
-- url     : https://prove2.me/theorems/356ecdd2-c16f-4e50-acb0-e9f8a0e3ec19
-- title:
--   Cut Quot: measurable G
-- statement:
--   The Cut Quot construction uses the measurable G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutoffComputesBesselQuotientIntegral.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutoffComputesBesselQuotientIntegral.lean#L93-L97

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.CutQuot

theorem GlobalTheory.Amp.CutQuot.measurable_G (k r : ℕ) : MeasurableSet {x : Mt k r | Matrix.of x ∈ GG k r} := by sorry
