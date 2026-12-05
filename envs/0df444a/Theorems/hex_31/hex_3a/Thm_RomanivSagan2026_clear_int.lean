-- Prove2me | Theorems.hex_31.hex_3a.Thm_RomanivSagan2026_clear_int
-- name    : RomanivSagan2026.clear_int
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:49:51.424449+00:00
-- url     : https://prove2.me/theorems/313a7253-7a10-52d7-902a-34194ecdde4d
-- title:
--   Clear(Z) = {-2, -1, 0, 1, 2}
-- statement:
--   An integer $a$ is clear if and only if $-2\le a\le 2$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 2, Proposition 1(3) and its proof

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem clear_int (a : ℤ) : IsClear a ↔ -2 ≤ a ∧ a ≤ 2 := by sorry

end RomanivSagan2026
