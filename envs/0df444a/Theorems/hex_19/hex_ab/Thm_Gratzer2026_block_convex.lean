-- Prove2me | Theorems.hex_19.hex_ab.Thm_Gratzer2026_block_convex
-- name    : Gratzer2026.block_convex
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:45:24.563853+00:00
-- url     : https://prove2.me/theorems/19ab573f-1d09-5506-a44f-4b013ff25ee9
-- title:
--   Congruence blocks are convex
-- statement:
--   If $\theta$ is a lattice congruence, $a\le x\le b$ and $a\equiv b\pmod\theta$, then $a\equiv x\pmod\theta$.
-- source:
--   G. Grätzer, Which finite lattice extensions preserve congruence density?, arXiv:2612.07935v1 (2026), Section 2 (standard fact used throughout)

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026

theorem block_convex {α : Type*} [Lattice α] (c : LatticeCon α) {a x b : α} (hax : a ≤ x)
    (hxb : x ≤ b) (hab : c.r a b) : c.r a x := by sorry

end Gratzer2026
