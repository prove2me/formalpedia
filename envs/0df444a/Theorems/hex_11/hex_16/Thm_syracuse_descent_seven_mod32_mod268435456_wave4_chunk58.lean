-- Prove2me | Theorems.hex_11.hex_16.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk58
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk58
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:17.081731+00:00
-- url     : https://prove2.me/theorems/11163fc1-2e4a-529d-90f7-4cfc191c07ba
-- title:
--   Syracuse 15-step descent, wave 4 chunk 58 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 58 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_e8.Def_syracuseSevenMod32New28Step14Wave4Chunk58Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk58 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk58Classes) :
    syracuseStep^[15] n < n := by sorry
