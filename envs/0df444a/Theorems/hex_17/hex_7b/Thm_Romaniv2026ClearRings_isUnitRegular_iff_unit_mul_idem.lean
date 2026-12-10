-- Prove2me | Theorems.hex_17.hex_7b.Thm_Romaniv2026ClearRings_isUnitRegular_iff_unit_mul_idem
-- name    : Romaniv2026ClearRings.isUnitRegular_iff_unit_mul_idem
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:34:44.393883+00:00
-- url     : https://prove2.me/theorems/177bce3f-0d7e-5ab4-b945-23cd2f2a4365
-- title:
--   Unit-regular elements are unit times idempotent
-- statement:
--   r is unit-regular if and only if r = w f with f idempotent and w a unit.
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 1, proof of Proposition prop:equivalence

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace Romaniv2026ClearRings

open Matrix

theorem isUnitRegular_iff_unit_mul_idem {R : Type} [Ring R] (r : R) :
    IsUnitRegular r ↔ ∃ f w : R, IsIdempotentElem f ∧ IsUnit w ∧ r = w * f := by sorry

end Romaniv2026ClearRings
