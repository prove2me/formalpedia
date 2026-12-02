-- Prove2me | Theorems.hex_00.hex_2c.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk52
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk52
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:16.26055+00:00
-- url     : https://prove2.me/theorems/002c81b9-3529-50f1-ae20-f8a2f7c12f5d
-- title:
--   Syracuse 15-step descent, wave 4 chunk 52 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 52 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3b.hex_9e.Def_syracuseSevenMod32New28Step14Wave4Chunk52Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk52 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk52Classes) :
    syracuseStep^[15] n < n := by sorry
