-- Prove2me | Theorems.hex_2b.hex_49.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk162
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk162
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:10.288082+00:00
-- url     : https://prove2.me/theorems/2b49e826-529d-5170-a79f-3433fbb10f81
-- title:
--   Syracuse 15-step descent, wave 18 chunk 162 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 162 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b4.hex_3d.Def_syracuseSevenMod32New28Step16Wave18Chunk162Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk162 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk162Classes) :
    syracuseStep^[17] n < n := by sorry
