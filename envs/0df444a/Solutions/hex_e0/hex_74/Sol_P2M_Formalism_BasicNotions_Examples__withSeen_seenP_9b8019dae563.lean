-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__withSeen_seenP_9b8019dae563
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:22:42.944467+00:00
-- url     : https://prove2.me/submissions/32f9b156-4423-4335-aaf5-1e1ea89a35ce

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_91.hex_d4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_WithSeenTauOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (D : D7) (seen tau u) : ((withSeen D seen tau).fm u).seenP = seen u := rfl
end Formalism.BasicNotions.Examples₂
