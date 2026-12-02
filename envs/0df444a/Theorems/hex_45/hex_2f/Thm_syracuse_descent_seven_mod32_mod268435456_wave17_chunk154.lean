-- Prove2me | Theorems.hex_45.hex_2f.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk154
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk154
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.70917+00:00
-- url     : https://prove2.me/theorems/452f95a0-32e3-5486-85e8-325a608e0b31
-- title:
--   Syracuse 15-step descent, wave 17 chunk 154 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 154 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8e.hex_96.Def_syracuseSevenMod32New28Step16Wave17Chunk154Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk154 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk154Classes) :
    syracuseStep^[17] n < n := by sorry
