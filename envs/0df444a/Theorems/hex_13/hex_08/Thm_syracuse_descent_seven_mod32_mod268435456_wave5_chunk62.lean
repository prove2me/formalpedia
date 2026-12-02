-- Prove2me | Theorems.hex_13.hex_08.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk62
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk62
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:08.434647+00:00
-- url     : https://prove2.me/theorems/1308301c-514f-5736-ac1d-ae0a284519ce
-- title:
--   Syracuse 15-step descent, wave 5 chunk 62 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 62 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_9e.Def_syracuseSevenMod32New28Step14Wave5Chunk62Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk62 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk62Classes) :
    syracuseStep^[15] n < n := by sorry
