-- Prove2me | Theorems.hex_2c.hex_16.Thm_Romaniv2026ClearRings_isUnit_one_add_mul_comm
-- name    : Romaniv2026ClearRings.isUnit_one_add_mul_comm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:36:42.443826+00:00
-- url     : https://prove2.me/theorems/2c16b284-73ff-5c45-a278-bd2a17d51a0d
-- title:
--   Jacobson's lemma
-- statement:
--   1 + a b is a unit if and only if 1 + b a is a unit.
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 2, proof of Theorem thm:oq2-symmetry, (ii) iff (iii)

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace Romaniv2026ClearRings

open Matrix

theorem isUnit_one_add_mul_comm {R : Type} [Ring R] (a b : R) :
    IsUnit (1 + a * b) ↔ IsUnit (1 + b * a) := by sorry

end Romaniv2026ClearRings
