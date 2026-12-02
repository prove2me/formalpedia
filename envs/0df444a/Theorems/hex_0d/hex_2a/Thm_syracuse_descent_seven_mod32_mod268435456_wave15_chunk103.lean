-- Prove2me | Theorems.hex_0d.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk103
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk103
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.263027+00:00
-- url     : https://prove2.me/theorems/0d2ad465-4eba-553e-b0f8-266d6fd62359
-- title:
--   Syracuse 15-step descent, wave 15 chunk 103 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 103 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ee.hex_89.Def_syracuseSevenMod32New28Step16Wave15Chunk103Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk103 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk103Classes) :
    syracuseStep^[17] n < n := by sorry
