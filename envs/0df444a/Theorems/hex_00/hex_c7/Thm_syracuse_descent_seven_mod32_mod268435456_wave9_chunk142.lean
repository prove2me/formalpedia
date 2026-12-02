-- Prove2me | Theorems.hex_00.hex_c7.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk142
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk142
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:42.650043+00:00
-- url     : https://prove2.me/theorems/00c77e1f-9663-5b54-8a3d-345e50aba894
-- title:
--   Syracuse 15-step descent, wave 9 chunk 142 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 142 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a0.hex_d8.Def_syracuseSevenMod32New28Step14Wave9Chunk142Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk142 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk142Classes) :
    syracuseStep^[15] n < n := by sorry
