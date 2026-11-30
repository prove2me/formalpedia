-- Prove2me | Theorems.hex_14.hex_10.Thm_GlobalTheory_LoopV_Cover_countable_of_discrete
-- name    : GlobalTheory.LoopV.Cover.countable_of_discrete
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:52:37.550878+00:00
-- url     : https://prove2.me/theorems/141015b3-2a10-490c-91ca-d197c7c31d23
-- title:
--   Cover: countable of discrete
-- statement:
--   The Cover construction uses the countable of discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L134-L139

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
omit [MeasurableSpace E] [BorelSpace E]

theorem GlobalTheory.LoopV.Cover.countable_of_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ] : Countable Λ := by sorry
