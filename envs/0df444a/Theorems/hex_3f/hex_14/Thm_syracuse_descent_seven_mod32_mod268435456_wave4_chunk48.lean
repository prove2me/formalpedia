-- Prove2me | Theorems.hex_3f.hex_14.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk48
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk48
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:15.59488+00:00
-- url     : https://prove2.me/theorems/3f14c20c-44b6-58cf-be6f-e687859e91d6
-- title:
--   Syracuse 15-step descent, wave 4 chunk 48 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 48 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a5.hex_0a.Def_syracuseSevenMod32New28Step14Wave4Chunk48Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk48 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk48Classes) :
    syracuseStep^[15] n < n := by sorry
