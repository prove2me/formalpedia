-- Prove2me | Theorems.hex_2d.hex_ea.Thm_PositivityTheory_RgHe3_discrete_series_bound_of_inputs
-- name    : PositivityTheory.RgHe3.discrete_series_bound_of_inputs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:31:17.478481+00:00
-- url     : https://prove2.me/theorems/2dea38eb-2ae1-5662-801e-b0ef8f5c77cd
-- title:
--   Rg He3: discrete series bound of inputs
-- statement:
--   The Rg He3 construction uses the discrete series bound of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/SquareAbsoluteBounds/DiscreteSeriesBoundOfInputs.lean#L24-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/SquareAbsoluteBounds/DiscreteSeriesBoundOfInputs.lean#L24-L81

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

theorem PositivityTheory.RgHe3.discrete_series_bound_of_inputs : Comp → Parts → Cut → Ascent → Descent → IntWt → HCOf → Ident → Core := by sorry
