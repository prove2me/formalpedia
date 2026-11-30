-- Prove2me | Theorems.hex_40.hex_62.Thm_GlobalTheory_Amp_YMeas_measurable_gramProj
-- name    : GlobalTheory.Amp.YMeas.measurable_gramProj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:36:14.423127+00:00
-- url     : https://prove2.me/theorems/40628ab1-1ab3-599e-9efd-616f68163081
-- title:
--   YMeas: measurable gram Proj
-- statement:
--   The YMeas construction uses the measurable gram Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableFlagGramNumberNormalizedIndicator.lean#L64-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableFlagGramNumberNormalizedIndicator.lean#L64-L93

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

theorem GlobalTheory.Amp.YMeas.measurable_gramProj (k r j : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : Mat k r)
    (w : Fin j → Fin (2 * r + k + 1) → ℂ) :
    Measurable fun x : {x : Mt k r | Matrix.of x ∈ GG k r} =>
      gramProj (Ppos k r z z' γ (Matrix.of x.1)) (fun a : Fin j => (Matrix.of x.1 : Mat k r)⁻¹ *ᵥ w a) := by sorry
