-- Prove2me | Theorems.hex_2d.hex_ea.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk129
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk129
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.314675+00:00
-- url     : https://prove2.me/theorems/2dea62e7-4bef-5fce-9e48-eaa87de9af1f
-- title:
--   Syracuse 15-step descent, wave 8 chunk 129 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 129 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2f.hex_d3.Def_syracuseSevenMod32New28Step14Wave8Chunk129Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk129 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk129Classes) :
    syracuseStep^[15] n < n := by sorry
