-- Prove2me | Theorems.hex_3e.hex_2c.Thm_Formalism_L2_G_Oc_val
-- name    : Formalism.L2.G.Oc_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:49:41.518843+00:00
-- url     : https://prove2.me/theorems/3e2ccd31-9139-5d88-bcc5-1aa522e17a95
-- title:
--   G: Oc val
-- statement:
--   The G construction uses the Oc val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L43-L57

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

theorem Formalism.L2.G.Oc_val (x : Kc p) : x ∈ Oc p ∨ x⁻¹ ∈ Oc p := by sorry
