-- Prove2me | solution 1 for GlobalTheory.T.metric_translation_pullback_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:37:45.39805+00:00
-- url     : https://prove2.me/submissions/ba3a1f2c-df80-4bd0-a14d-0624c1c500cf

import Mathlib
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ca.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlatStatement
import Theorems.hex_7d.hex_11.Thm_GlobalTheory_FlatTransl_translate_isMetric_chernIsFlat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (M : Submodule ℤ (Fl g)) (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ), IsMetric B τ M j h → ChernIsFlat B τ h → ∀ x : Fl g, IsMetric B τ M (translPullFactor τ x j) (fun P => h (transl τ x P)) ∧ ChernIsFlat B τ (fun P => h (transl τ x P)) := by
  first | exact @GlobalTheory.FlatTransl.translate_isMetric_chernIsFlat | exact GlobalTheory.FlatTransl.translate_isMetric_chernIsFlat | (intros; apply GlobalTheory.FlatTransl.translate_isMetric_chernIsFlat <;> assumption)
end _root_.GlobalTheory.T
