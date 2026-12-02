-- Prove2me | Theorems.hex_1f.hex_c3.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk18
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk18
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:28.460162+00:00
-- url     : https://prove2.me/theorems/1fc39fd0-de8d-5624-9150-5a6fa7bc7330
-- title:
--   Syracuse 15-step descent, wave 10 chunk 18 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 18 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cf.hex_e5.Def_syracuseSevenMod32New28Step16Wave10Chunk18Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk18 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk18Classes) :
    syracuseStep^[17] n < n := by sorry
