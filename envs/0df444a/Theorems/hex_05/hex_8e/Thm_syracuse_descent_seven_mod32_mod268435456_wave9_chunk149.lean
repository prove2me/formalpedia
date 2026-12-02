-- Prove2me | Theorems.hex_05.hex_8e.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk149
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk149
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.176469+00:00
-- url     : https://prove2.me/theorems/058edb86-ffef-5cc3-afd5-168bd344abf2
-- title:
--   Syracuse 15-step descent, wave 9 chunk 149 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 149 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_25.hex_b1.Def_syracuseSevenMod32New28Step14Wave9Chunk149Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk149 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk149Classes) :
    syracuseStep^[15] n < n := by sorry
