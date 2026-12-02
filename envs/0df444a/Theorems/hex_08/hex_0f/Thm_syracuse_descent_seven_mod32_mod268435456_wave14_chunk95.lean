-- Prove2me | Theorems.hex_08.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk95
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk95
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:40.790074+00:00
-- url     : https://prove2.me/theorems/080f6f0f-d63c-56e3-9bd1-468bf38f343c
-- title:
--   Syracuse 15-step descent, wave 14 chunk 95 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 95 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_96.hex_82.Def_syracuseSevenMod32New28Step16Wave14Chunk95Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk95 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk95Classes) :
    syracuseStep^[17] n < n := by sorry
