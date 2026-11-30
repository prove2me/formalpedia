-- Prove2me | solution 1 for Formalism.MainNotions.SizesAt.eleven_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:56:01.538803+00:00
-- url     : https://prove2.me/submissions/1fb8c837-9d27-4682-842e-be8ea660373b

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions
namespace SizesAt
theorem _root_.solution {D : D7} {L : SizeData₂ D} (S : SizesAt L) : 11 ≤ D.host.splitBound :=
  S.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end SizesAt
end Formalism.MainNotions
