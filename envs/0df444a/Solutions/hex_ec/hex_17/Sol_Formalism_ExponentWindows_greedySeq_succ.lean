-- Prove2me | solution 1 for Formalism.ExponentWindows.greedySeq_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:31:26.169933+00:00
-- url     : https://prove2.me/submissions/e3da42db-4d11-41b0-a2ff-e9697fdd9ff5

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} {A F : ℕ → Prop}
namespace Formalism.ExponentWindows
theorem _root_.solution (m : ℕ) :
    greedySeq j A F (m + 1) = greedyStep j A F (greedySeq j A F m) := rfl
end Formalism.ExponentWindows
