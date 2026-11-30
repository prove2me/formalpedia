-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.det_eq_Dl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:59:14.341751+00:00
-- url     : https://prove2.me/submissions/07abf797-b00b-4921-a9d3-4ee499a0b4a2

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_9e.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairingOmegaPrimeZ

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
open Formalism.MainNotions.S Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable (F : FlagG S r T) (F' : FlagG S r T')
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution : (Zhat F F').det = Dl F F' (r + 1) := by
  unfold Dl leadMinorE
  rw [dif_pos le_rfl]
  congr 1
end Formalism.L2.SG.NGCut.NormalVectorPairings
