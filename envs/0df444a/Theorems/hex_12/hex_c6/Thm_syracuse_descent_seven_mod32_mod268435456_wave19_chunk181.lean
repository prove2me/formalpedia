-- Prove2me | Theorems.hex_12.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk181
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk181
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:49.735407+00:00
-- url     : https://prove2.me/theorems/12c6da06-b6c2-5cb5-a9c4-2cef70064fa7
-- title:
--   Syracuse 15-step descent, wave 19 chunk 181 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 181 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_02.hex_3b.Def_syracuseSevenMod32New28Step16Wave19Chunk181Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk181 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk181Classes) :
    syracuseStep^[17] n < n := by sorry
