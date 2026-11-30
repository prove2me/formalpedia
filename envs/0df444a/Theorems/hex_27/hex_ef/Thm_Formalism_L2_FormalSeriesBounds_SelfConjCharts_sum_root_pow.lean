-- Prove2me | Theorems.hex_27.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_sum_root_pow
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.sum_root_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:31:04.013835+00:00
-- url     : https://prove2.me/theorems/27ef720d-c17a-5621-ba57-0c145e8c9c01
-- title:
--   Self Conj Charts: sum root pow
-- statement:
--   The Self Conj Charts construction uses the sum root pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SumRescaleTySTwo.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SumRescaleTySTwo.lean#L37-L43

import Definitions.hex_64.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_CoeffOneAlongCvLg
import Definitions.hex_b3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_SumRescaleTySTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.sum_root_pow {l : ℕ} {ζ : C} (hζ : IsPrimitiveRoot ζ l) (j : ℕ) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range l, (ζ ^ k) ^ (l ^ j) = (l : C) := by sorry
