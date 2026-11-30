-- Prove2me | solution 1 for Formalism.NOK.eTotal_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:49:54.037123+00:00
-- url     : https://prove2.me/submissions/6bbf284c-8f2d-4732-8654-735bba370fec

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_ac.hex_84.Def_Formalism_GaussValuationBounds_GaussValueContraction_ExponentSumIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution : ETotal := by
  intro r s k g e hr hs hg he
  rw [max_eq_right (by nlinarith [mul_nonneg hg he])]; ring
end Formalism.NOK
