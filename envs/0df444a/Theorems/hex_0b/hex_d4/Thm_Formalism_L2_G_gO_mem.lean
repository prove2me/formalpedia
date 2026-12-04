-- Prove2me | Theorems.hex_0b.hex_d4.Thm_Formalism_L2_G_gO_mem
-- name    : Formalism.L2.G.gO_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:49:53.152304+00:00
-- url     : https://prove2.me/theorems/0bd43b8e-fe88-5cc5-8a0b-0cd85aa3d2ab
-- title:
--   G: g O mem
-- statement:
--   The G construction uses the g O mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L127-L129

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
variable (n : ℕ)

theorem Formalism.L2.G.gO_mem (z : OO p n) : gO p n z ∈ Oc p := by sorry
