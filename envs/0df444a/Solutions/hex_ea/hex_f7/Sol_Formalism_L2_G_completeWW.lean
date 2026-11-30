-- Prove2me | solution 1 for Formalism.L2.G.completeWW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:34:18.64582+00:00
-- url     : https://prove2.me/submissions/ec5e21f6-ece2-4b19-89b1-416c4620608d

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.G
theorem _root_.solution : IsAdicComplete (maximalIdeal (WW p)) (WW p) := by
  rw [(WittVector.irreducible p (k := kb p)).maximalIdeal_eq]
  infer_instance
end Formalism.L2.G
