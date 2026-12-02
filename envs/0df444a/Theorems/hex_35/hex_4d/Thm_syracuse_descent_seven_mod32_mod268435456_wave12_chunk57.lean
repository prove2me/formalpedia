-- Prove2me | Theorems.hex_35.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk57
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk57
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:50.302154+00:00
-- url     : https://prove2.me/theorems/354dde01-c6ab-5173-8165-d51fdc63aa46
-- title:
--   Syracuse 15-step descent, wave 12 chunk 57 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 57 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_b6.Def_syracuseSevenMod32New28Step16Wave12Chunk57Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk57 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk57Classes) :
    syracuseStep^[17] n < n := by sorry
