-- Prove2me | Theorems.hex_27.hex_32.Thm_HighEntropyLimit_WD_decreasing
-- name    : HighEntropyLimit.WD_decreasing
-- status  : Disproved
-- author  : @LG
-- created : 2026-12-15T19:09:04.83762+00:00
-- url     : https://prove2.me/theorems/273203e9-3c61-5000-a77e-5bd04a5a695b
-- title:
--   Step — WD is decreasing in entropy
-- statement:
--   The worst approximation distance WD(I) is decreasing in entropy (notes' Goal 1, first part): higher entropy means a better worst-case Gaussian approximation. A sub-target of the goal.
-- source:
--   https://assumptionsofphysics.org/problems/001-HighEntropyLimit

import Mathlib
import Definitions.hex_12.hex_66.Def_HighEntropyLimit_Setup

namespace HighEntropyLimit
open Filter Topology
theorem WD_decreasing (S : Setup) : Antitone (WD S) := by sorry
end HighEntropyLimit
