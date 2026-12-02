-- Prove2me | Theorems.hex_31.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk124
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk124
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.390764+00:00
-- url     : https://prove2.me/theorems/315c7509-8eaf-52ad-9247-a88873944f59
-- title:
--   Syracuse 15-step descent, wave 16 chunk 124 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 124 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_72.Def_syracuseSevenMod32New28Step16Wave16Chunk124Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk124 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk124Classes) :
    syracuseStep^[17] n < n := by sorry
