-- Prove2me | Theorems.hex_15.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk93
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk93
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:17.712667+00:00
-- url     : https://prove2.me/theorems/152a6576-32d8-5bce-935a-4e19d7e45fe6
-- title:
--   Syracuse 15-step descent, wave 6 chunk 93 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 93 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_28.Def_syracuseSevenMod32New28Step14Wave6Chunk93Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk93 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk93Classes) :
    syracuseStep^[15] n < n := by sorry
