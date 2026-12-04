-- Prove2me | Theorems.hex_23.hex_c2.Thm_GlobalTheory_T_amplitudeMultOneDecay_of_largeGapHypotheses
-- name    : GlobalTheory.T.amplitudeMultOneDecay_of_largeGapHypotheses
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:38:18.827092+00:00
-- url     : https://prove2.me/theorems/23c26445-013e-5508-86a6-bff0dfa9f64b
-- title:
--   T: amplitude Mult One Decay of large Gap Hypotheses
-- statement:
--   The T construction uses the amplitude Mult One Decay of large Gap Hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeMultOneDecayOfLargeGapHypothesesStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeMultOneDecayOfLargeGapHypothesesStatement.lean#L10-L11

import Mathlib
import Definitions.hex_f5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeMultOneDecayOfLargeGapHypotheses
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_22.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeMultOneDecayOfLargeGapHypothesesStatement
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.amplitudeMultOneDecay_of_largeGapHypotheses : GlobalTheory.GapIn.Hyp → ∀ Cg cb Cu cT CT C0 : ℝ, ∃ m₀ : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl : ℝ), Big D large₂ Cl m₀ → LocIn D large₂ C' Cl Cg cb Cu cT CT C0 := by sorry
