-- Prove2me | Theorems.hex_0d.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk77
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk77
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:10.165124+00:00
-- url     : https://prove2.me/theorems/0d0bb4e2-cf13-503a-8d6a-5c8bbd398489
-- title:
--   Syracuse 15-step descent, wave 5 chunk 77 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 77 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c3.hex_5d.Def_syracuseSevenMod32New28Step14Wave5Chunk77Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk77 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk77Classes) :
    syracuseStep^[15] n < n := by sorry
