-- Prove2me | Theorems.hex_26.hex_ff.Thm_GlobalTheory_LatFacts_covAt_dual
-- name    : GlobalTheory.LatFacts.covAt_dual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:37:02.565274+00:00
-- url     : https://prove2.me/theorems/26ff68fc-9731-56a6-9029-2f2a05a8789c
-- title:
--   Lat Facts: cov At dual
-- statement:
--   The Lat Facts construction uses the cov At dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TranslatedLatticeAtInfinityFullCovolumeDual.lean#L107-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TranslatedLatticeAtInfinityFullCovolumeDual.lean#L107-L131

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

theorem GlobalTheory.LatFacts.covAt_dual (b : Basis (Idx E j) ℝ (VecInf E j)) :
    covAt E j (dualAt E j (Submodule.span ℤ (Set.range b))) = (covAt E j (Submodule.span ℤ (Set.range b)))⁻¹ := by sorry
