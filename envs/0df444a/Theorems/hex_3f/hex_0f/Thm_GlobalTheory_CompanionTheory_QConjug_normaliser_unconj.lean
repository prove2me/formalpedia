-- Prove2me | Theorems.hex_3f.hex_0f.Thm_GlobalTheory_CompanionTheory_QConjug_normaliser_unconj
-- name    : GlobalTheory.CompanionTheory.QConjug.normaliser_unconj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:38:20.336489+00:00
-- url     : https://prove2.me/theorems/3f0f1f1b-d22b-5fb5-a94b-5450adad8b45
-- title:
--   QConjug: normaliser unconj
-- statement:
--   The QConjug construction uses the normaliser unconj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormaliserUnconj.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormaliserUnconj.lean#L36-L42

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_6f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormaliserUnconj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QConjug
variable {G : Type} [Group G]
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]

theorem GlobalTheory.CompanionTheory.QConjug.normaliser_unconj {H H' : Subgroup G} {g : G} (hH' : ∀ x, x ∈ H' ↔ g * x * g⁻¹ ∈ H)
    {ρ : G → ℝ≥0∞} (hρ : IsQuotNormaliser H' Measure.count ρ) :
    IsQuotNormaliser H Measure.count (fun x => ρ (g⁻¹ * x)) := by sorry
