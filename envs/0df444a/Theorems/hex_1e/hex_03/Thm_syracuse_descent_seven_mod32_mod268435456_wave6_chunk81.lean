-- Prove2me | Theorems.hex_1e.hex_03.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk81
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk81
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:16.716913+00:00
-- url     : https://prove2.me/theorems/1e030445-d957-5015-8dfa-294110c28159
-- title:
--   Syracuse 15-step descent, wave 6 chunk 81 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 81 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e3.hex_b7.Def_syracuseSevenMod32New28Step14Wave6Chunk81Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk81 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk81Classes) :
    syracuseStep^[15] n < n := by sorry
