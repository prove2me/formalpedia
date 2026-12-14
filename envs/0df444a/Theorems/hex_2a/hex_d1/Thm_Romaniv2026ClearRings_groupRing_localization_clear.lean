-- Prove2me | Theorems.hex_2a.hex_d1.Thm_Romaniv2026ClearRings_groupRing_localization_clear
-- name    : Romaniv2026ClearRings.groupRing_localization_clear
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:34:18.758064+00:00
-- url     : https://prove2.me/theorems/2ad1981f-ae59-5f7c-a682-8cfab05ada84
-- title:
--   Theorem 5.2 (ii): Z_(p)[G] is clear
-- statement:
--   For every prime p and every finite abelian group G, the group ring of G over the localization Z_(p) is a clear ring.
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 5, Theorem thm:group-rings (ii)

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace Romaniv2026ClearRings

open Matrix

theorem groupRing_localization_clear (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsPrime]
    (G : Type) [CommGroup G] [Finite G] :
    IsClearRing (MonoidAlgebra (Localization.AtPrime (Ideal.span {(p : ℤ)})) G) := by sorry

end Romaniv2026ClearRings
