-- Prove2me | Theorems.hex_10.hex_60.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk83
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk83
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:16.89747+00:00
-- url     : https://prove2.me/theorems/1060c00d-bf34-55d1-8a9a-e2e18f4ca250
-- title:
--   Syracuse 15-step descent, wave 6 chunk 83 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 83 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_ab.Def_syracuseSevenMod32New28Step14Wave6Chunk83Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk83 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk83Classes) :
    syracuseStep^[15] n < n := by sorry
