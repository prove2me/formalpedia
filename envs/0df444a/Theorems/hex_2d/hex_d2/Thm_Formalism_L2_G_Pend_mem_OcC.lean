-- Prove2me | Theorems.hex_2d.hex_d2.Thm_Formalism_L2_G_Pend_mem_OcC
-- name    : Formalism.L2.G.Pend.mem_OcC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:25:42.304495+00:00
-- url     : https://prove2.me/theorems/2dd2b415-5cbd-5bce-9f57-24900488e399
-- title:
--   Pend: mem Oc C
-- statement:
--   The Pend construction uses the mem Oc C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WittEmbeddingsCompatible.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WittEmbeddingsCompatible.lean#L35-L35

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_09.hex_b3.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittEmbeddingsCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}

theorem Formalism.L2.G.Pend.mem_OcC (x : ℂ_[p]) : x ∈ OcC p ↔ ‖x‖ ≤ 1 := by sorry
