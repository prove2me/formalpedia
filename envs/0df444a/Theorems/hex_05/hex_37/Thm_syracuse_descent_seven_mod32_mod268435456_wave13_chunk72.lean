-- Prove2me | Theorems.hex_05.hex_37.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk72
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk72
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:34.445152+00:00
-- url     : https://prove2.me/theorems/05370d16-4b1b-5c71-9764-a59836321d26
-- title:
--   Syracuse 15-step descent, wave 13 chunk 72 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 72 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b1.hex_20.Def_syracuseSevenMod32New28Step16Wave13Chunk72Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk72 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk72Classes) :
    syracuseStep^[17] n < n := by sorry
