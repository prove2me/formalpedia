-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.Fil.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:05:31.426756+00:00
-- url     : https://prove2.me/submissions/61841bd5-7210-4388-958e-1ebead369faa

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
namespace Fil
theorem _root_.solution {p : ℕ} {X : Mat k r} (hX : Fil p X) : Fil p (-X) :=
  fun i j h => by rw [Matrix.neg_apply, hX i j h, neg_zero]
end Fil
end Formalism.MainNotions.BridgeCSB
