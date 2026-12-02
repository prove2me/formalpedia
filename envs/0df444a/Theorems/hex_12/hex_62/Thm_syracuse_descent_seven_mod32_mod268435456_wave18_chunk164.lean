-- Prove2me | Theorems.hex_12.hex_62.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk164
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk164
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:10.395969+00:00
-- url     : https://prove2.me/theorems/1262cae1-c0b8-5c9c-afa9-2c47f28dc6fb
-- title:
--   Syracuse 15-step descent, wave 18 chunk 164 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 164 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b0.hex_70.Def_syracuseSevenMod32New28Step16Wave18Chunk164Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk164 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk164Classes) :
    syracuseStep^[17] n < n := by sorry
