-- Prove2me | Theorems.hex_2e.hex_ef.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk44
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk44
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:49.194312+00:00
-- url     : https://prove2.me/theorems/2eefd40b-d199-53b0-b46e-7295fbca7a58
-- title:
--   Syracuse 15-step descent, wave 12 chunk 44 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 44 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_54.hex_f1.Def_syracuseSevenMod32New28Step16Wave12Chunk44Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk44 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk44Classes) :
    syracuseStep^[17] n < n := by sorry
