-- Prove2me | Theorems.hex_44.hex_fc.Thm_PositivityTheory_RgDs_Hilb_hilbert_cone_of_stable_mollifier
-- name    : PositivityTheory.RgDs.Hilb.hilbert_cone_of_stable_mollifier
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:44:34.009429+00:00
-- url     : https://prove2.me/theorems/44fc0774-fbf5-53b6-8e71-e6d3d3a41fe3
-- title:
--   Hilb: hilbert cone of stable mollifier
-- statement:
--   The Hilb construction uses the hilbert cone of stable mollifier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/DiscreteSeriesHilbert/HilbertConeOfStableMollifier.lean#L11-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/DiscreteSeriesHilbert/HilbertConeOfStableMollifier.lean#L11-L67

import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_72.hex_65.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_HilbertConeOfStableMollifier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgDs PositivityTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS

theorem PositivityTheory.RgDs.Hilb.hilbert_cone_of_stable_mollifier : StepStable → StepMoll → StepWtSpan → StepCone := by sorry
