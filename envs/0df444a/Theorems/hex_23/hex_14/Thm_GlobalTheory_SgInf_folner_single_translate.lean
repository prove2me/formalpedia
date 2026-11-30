-- Prove2me | Theorems.hex_23.hex_14.Thm_GlobalTheory_SgInf_folner_single_translate
-- name    : GlobalTheory.SgInf.folner_single_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:52:50.923723+00:00
-- url     : https://prove2.me/theorems/23146033-11e9-5b84-9e5d-6310a5843e1a
-- title:
--   Sg Inf: folner single translate
-- statement:
--   The Sg Inf construction uses the folner single translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FolnerSingleTranslateProportionTendstoOne.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FolnerSingleTranslateProportionTendstoOne.lean#L9-L18

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_22.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FolnerSingleTranslateProportionTendstoOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf

theorem GlobalTheory.SgInf.folner_single_translate : ∀ (k r : ℕ) (S : Set (Mat k r)) (μ : Measure (Mt k r))
    (Om : ℕ → Set (Mt k r)), IsFolner S μ Om → ∀ p ∈ S,
    Filter.Tendsto (fun j => μ {s | s ∈ Om j ∧ lmulM p s ∈ Om j} / μ (Om j)) Filter.atTop (nhds 1) := by sorry
