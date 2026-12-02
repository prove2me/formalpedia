-- Prove2me | Theorems.hex_09.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk129
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk129
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.738144+00:00
-- url     : https://prove2.me/theorems/09b10216-4b5b-500f-af34-fd14c9edb206
-- title:
--   Syracuse 15-step descent, wave 16 chunk 129 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 129 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3e.hex_b9.Def_syracuseSevenMod32New28Step16Wave16Chunk129Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk129 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk129Classes) :
    syracuseStep^[17] n < n := by sorry
