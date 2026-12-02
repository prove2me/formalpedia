-- Prove2me | Theorems.hex_46.hex_bc.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk28
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk28
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:57.410057+00:00
-- url     : https://prove2.me/theorems/46bc8b7a-d6a9-5da2-b124-7f252a180da6
-- title:
--   Syracuse 15-step descent, wave 21 chunk 28 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 28 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_01.hex_ed.Def_syracuseSevenMod32New30Step14Wave21Chunk28Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk28 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk28Classes) :
    syracuseStep^[15] n < n := by sorry
