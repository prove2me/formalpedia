-- Prove2me | Theorems.hex_30.hex_19.Thm_Ning2026AFK_davenport_6_15
-- name    : Ning2026AFK.davenport_6_15
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:16:58.987315+00:00
-- url     : https://prove2.me/theorems/3019dd42-b89a-54a2-b6df-aae51ee23204
-- title:
--   $D(\mathbb Z_6^{15})>76$
-- statement:
--   $D((\mathbb Z/6\mathbb Z)^{15})>15\cdot5+1=76$, so the van Emde Boas-Kruyswijk equality fails for $k=6$, $r=15$.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Section 4

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem davenport_6_15 : 15 * (6 - 1) + 1 < davenport 6 15 := by sorry

end Ning2026AFK
