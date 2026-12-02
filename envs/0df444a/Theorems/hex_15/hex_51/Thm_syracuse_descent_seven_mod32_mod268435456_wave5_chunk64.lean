-- Prove2me | Theorems.hex_15.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk64
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk64
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:08.614512+00:00
-- url     : https://prove2.me/theorems/1551ae18-3237-5876-8388-3acf62f0429a
-- title:
--   Syracuse 15-step descent, wave 5 chunk 64 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 64 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_51.hex_a1.Def_syracuseSevenMod32New28Step14Wave5Chunk64Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk64 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk64Classes) :
    syracuseStep^[15] n < n := by sorry
