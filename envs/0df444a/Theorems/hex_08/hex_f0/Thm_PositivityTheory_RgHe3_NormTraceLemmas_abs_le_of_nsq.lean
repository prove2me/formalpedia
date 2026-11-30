-- Prove2me | Theorems.hex_08.hex_f0.Thm_PositivityTheory_RgHe3_NormTraceLemmas_abs_le_of_nsq
-- name    : PositivityTheory.RgHe3.NormTraceLemmas.abs_le_of_nsq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:31:18.792222+00:00
-- url     : https://prove2.me/theorems/08f002bc-14e0-54a5-9186-83c9ea0642bf
-- title:
--   Norm Trace Lemmas: abs le of nsq
-- statement:
--   The Norm Trace Lemmas construction uses the abs le of nsq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/SquareAbsoluteBounds/DiscreteSeriesBoundOfInputs.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/SquareAbsoluteBounds/DiscreteSeriesBoundOfInputs.lean#L15-L20

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_da.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_SquareAbsoluteBounds_DiscreteSeriesBoundOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.NormTraceLemmas

theorem PositivityTheory.RgHe3.NormTraceLemmas.abs_le_of_nsq {n : ℕ} (u : Fin n → ℝ) (T : ℝ) (h : nsq u ≤ T) (a : Fin n) : |u a| ≤ Real.sqrt T := by sorry
