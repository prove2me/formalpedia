-- Prove2me | solution 1 for GlobalTheory.Published.GreenCuspidal.green
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:05:58.594689+00:00
-- url     : https://prove2.me/submissions/72369c19-2084-4cd2-99f8-0595cf46af34

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
namespace GreenCuspidal
theorem _root_.solution (h : GreenCuspidal) : GlobalTheory.GLq.Green := h
end GreenCuspidal
end GlobalTheory.Published
