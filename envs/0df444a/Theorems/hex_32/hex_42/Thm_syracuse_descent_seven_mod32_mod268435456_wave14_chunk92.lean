-- Prove2me | Theorems.hex_32.hex_42.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk92
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk92
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:40.660976+00:00
-- url     : https://prove2.me/theorems/3242e1aa-39a1-5f18-9dec-7ffaacbe18ff
-- title:
--   Syracuse 15-step descent, wave 14 chunk 92 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 92 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_78.Def_syracuseSevenMod32New28Step16Wave14Chunk92Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk92 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk92Classes) :
    syracuseStep^[17] n < n := by sorry
