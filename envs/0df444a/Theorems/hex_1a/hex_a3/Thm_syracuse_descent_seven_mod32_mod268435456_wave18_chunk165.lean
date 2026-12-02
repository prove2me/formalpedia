-- Prove2me | Theorems.hex_1a.hex_a3.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk165
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk165
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:10.504172+00:00
-- url     : https://prove2.me/theorems/1aa3a6bb-819f-5022-9fae-cd6e944a41d2
-- title:
--   Syracuse 15-step descent, wave 18 chunk 165 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 165 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5f.hex_84.Def_syracuseSevenMod32New28Step16Wave18Chunk165Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk165 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk165Classes) :
    syracuseStep^[17] n < n := by sorry
