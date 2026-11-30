-- Prove2me | Theorems.hex_0e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_mmA_sum
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.mmA_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:31:23.168217+00:00
-- url     : https://prove2.me/theorems/0e4418ef-a30b-5aa5-9e90-b2c11b8888ed
-- title:
--   Self Conj Charts: mm A sum
-- statement:
--   The Self Conj Charts construction uses the mm A sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SumRescaleTySTwo.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SumRescaleTySTwo.lean#L64-L65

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
variable {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.mmA_sum {ι : Type} (s : Finset ι) (f : ι → C) (h : ∀ i ∈ s, V.MM (f i)) : V.MM (∑ i ∈ s, f i) := by sorry
