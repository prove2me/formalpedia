-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Lemmas.kw_of_cutSB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:13:24.853522+00:00
-- url     : https://prove2.me/submissions/f6bbecc1-1a61-47e1-98bc-3915ac1021e5

import Definitions.hex_7b.hex_29.Def_Formalism_PeriodIntegrals_NablaSpans_ExpansionCoeffValuationGe
import Definitions.hex_0b.hex_fd.Def_Formalism_PeriodIntegrals_NablaSpans_MinorProdSpanHasCompl
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_a2.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MinorSpanCompl
import Definitions.hex_8a.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_WeightFramesOfSubgroupFrames
import Theorems.hex_1e.hex_98.Thm_minor_span_complement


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
theorem _root_.solution (h : CutKW.KWsb) : CutKW.KW := h minor_span_complement
end Formalism.MainNotions.DIV.Lemmas
