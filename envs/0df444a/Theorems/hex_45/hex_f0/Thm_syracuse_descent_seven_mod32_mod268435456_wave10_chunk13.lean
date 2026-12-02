-- Prove2me | Theorems.hex_45.hex_f0.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk13
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk13
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:26.954157+00:00
-- url     : https://prove2.me/theorems/45f01dcb-c5df-5b68-981e-a19f0597ddd6
-- title:
--   Syracuse 15-step descent, wave 10 chunk 13 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 13 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2a.hex_31.Def_syracuseSevenMod32New28Step16Wave10Chunk13Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk13 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk13Classes) :
    syracuseStep^[17] n < n := by sorry
