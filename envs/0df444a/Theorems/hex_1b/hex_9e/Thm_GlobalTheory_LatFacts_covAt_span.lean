-- Prove2me | Theorems.hex_1b.hex_9e.Thm_GlobalTheory_LatFacts_covAt_span
-- name    : GlobalTheory.LatFacts.covAt_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:28:48.887696+00:00
-- url     : https://prove2.me/theorems/1b9e117c-ac71-44f7-84d4-cd112755b334
-- title:
--   Lat Facts: cov At span
-- statement:
--   The Lat Facts construction uses the cov At span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TranslatedLatticeAtInfinityFullCovolumeDual.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TranslatedLatticeAtInfinityFullCovolumeDual.lean#L39-L41

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase Module
noncomputable section
open GlobalTheory GlobalTheory.LatFacts
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.LatFacts.covAt_span {ι : Type} [Fintype ι] (b : Basis ι ℝ (VecInf E j)) :
    covAt E j (Submodule.span ℤ (Set.range b)) = volume.real (ZSpan.fundamentalDomain b) := by sorry
