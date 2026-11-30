-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.dsum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:37:20.160946+00:00
-- url     : https://prove2.me/submissions/2298cec3-8e8d-43d0-bbeb-037a9fe71711

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution (p : ℕ) : dsum p 0 = 0 := by simp [dsum]
end DiscreteGroups.sglob.Stick
