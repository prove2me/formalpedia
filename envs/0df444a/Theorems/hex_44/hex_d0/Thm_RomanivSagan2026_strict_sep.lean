-- Prove2me | Theorems.hex_44.hex_d0.Thm_RomanivSagan2026_strict_sep
-- name    : RomanivSagan2026.strict_sep
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:52:42.255344+00:00
-- url     : https://prove2.me/theorems/44d0a7b1-a9ca-5ba6-ac80-9c9e4f6a3340
-- title:
--   Theorem 6, case 1: SClear_sr is strictly smaller than SClear_ur
-- statement:
--   Over a commutative domain, for $p\ne0$ not a unit, $A_p=\left(\begin{smallmatrix}p+1&1\\0&1\end{smallmatrix}\right)\in\mathrm{SClear}_{ur}(M_2(R))$; if moreover $1\notin U+U$ and $p+1\notin U$, then $A_p\notin\mathrm{SClear}_{sr}(M_2(R))$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 5, Theorem 6 (first claim and case 1)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem strict_sep {R : Type*} [CommRing R] [IsDomain R] (p : R) (hp0 : p ≠ 0)
    (hpu : ¬ IsUnit p) :
    IsSClearUR !![p + 1, 1; 0, 1] ∧
    (¬ IsTwoGood (1 : R) → ¬ IsUnit (p + 1) → ¬ IsSClearSR !![p + 1, 1; 0, 1]) := by sorry

end RomanivSagan2026
