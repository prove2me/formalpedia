-- Prove2me | Theorems.hex_04.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk99
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk99
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:40.613281+00:00
-- url     : https://prove2.me/theorems/049472ca-f8c2-5bf5-b1b1-3c4c8e2b2021
-- title:
--   Syracuse 15-step descent, wave 14 chunk 99 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 99 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5b.hex_b3.Def_syracuseSevenMod32New28Step16Wave14Chunk99Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk99 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk99Classes) :
    syracuseStep^[17] n < n := by sorry
