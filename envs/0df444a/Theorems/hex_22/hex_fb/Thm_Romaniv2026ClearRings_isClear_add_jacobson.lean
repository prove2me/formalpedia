-- Prove2me | Theorems.hex_22.hex_fb.Thm_Romaniv2026ClearRings_isClear_add_jacobson
-- name    : Romaniv2026ClearRings.isClear_add_jacobson
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:38:40.96768+00:00
-- url     : https://prove2.me/theorems/22fb6abf-62d0-5330-b620-a4eadc58e6e7
-- title:
--   Proposition 4.4: clear plus Jacobson radical is clear
-- statement:
--   If p is clear and j lies in the Jacobson radical, then p + j is clear.
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 4, Proposition prop:clear-ideal-jacobson

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace Romaniv2026ClearRings

open Matrix

theorem isClear_add_jacobson {R : Type} [Ring R] {p j : R} (hp : IsClear p)
    (hj : j ∈ Ideal.jacobson (⊥ : Ideal R)) : IsClear (p + j) := by sorry

end Romaniv2026ClearRings
