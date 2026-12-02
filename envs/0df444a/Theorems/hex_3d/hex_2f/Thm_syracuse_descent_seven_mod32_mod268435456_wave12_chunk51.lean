-- Prove2me | Theorems.hex_3d.hex_2f.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk51
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk51
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:49.431184+00:00
-- url     : https://prove2.me/theorems/3d2fdccb-d758-5719-ad26-a3b982a3cc46
-- title:
--   Syracuse 15-step descent, wave 12 chunk 51 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 51 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_78.hex_b7.Def_syracuseSevenMod32New28Step16Wave12Chunk51Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk51 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk51Classes) :
    syracuseStep^[17] n < n := by sorry
