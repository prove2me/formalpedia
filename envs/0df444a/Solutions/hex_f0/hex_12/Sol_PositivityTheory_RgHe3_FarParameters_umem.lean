-- Prove2me | solution 1 for PositivityTheory.RgHe3.FarParameters.umem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:09:18.59182+00:00
-- url     : https://prove2.me/submissions/ae854d6e-be65-47c7-bbda-863d608658c6

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_32.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_FarWeightBounds_LargeParameterSqrtBound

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
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.FarParameters
namespace PositivityTheory.RgHe3.FarParameters
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (h : Formalism.REAL.UJ ε) : um h ∈ UJset ε :=
  h.2
end PositivityTheory.RgHe3.FarParameters
