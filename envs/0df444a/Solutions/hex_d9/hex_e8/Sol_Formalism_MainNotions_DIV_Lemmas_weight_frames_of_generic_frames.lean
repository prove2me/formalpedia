-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Lemmas.weight_frames_of_generic_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:28:00.121996+00:00
-- url     : https://prove2.me/submissions/a766bf07-42de-447c-a748-4db9d9821cc9

import Definitions.hex_7b.hex_29.Def_Formalism_PeriodIntegrals_NablaSpans_ExpansionCoeffValuationGe
import Definitions.hex_0b.hex_fd.Def_Formalism_PeriodIntegrals_NablaSpans_MinorProdSpanHasCompl
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_a2.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MinorSpanCompl
import Definitions.hex_8a.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_WeightFramesOfSubgroupFrames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Lemmas
namespace Formalism.MainNotions.DIV.Lemmas
theorem _root_.solution (h : CutKW.KW) (D : D7) : Formalism.MainNotions.OrbitPlaces.ConclusionW D := by
  intro l _ N0 N1 nu Th B
  classical
  exact h _ l N0 N1 nu Th B
end Formalism.MainNotions.DIV.Lemmas
