-- Prove2me | Theorems.hex_47.hex_11.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk123
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk123
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.393454+00:00
-- url     : https://prove2.me/theorems/47115cde-aa7e-590e-acd2-242e33626d37
-- title:
--   Syracuse 15-step descent, wave 16 chunk 123 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 123 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_93.hex_7b.Def_syracuseSevenMod32New28Step16Wave16Chunk123Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk123 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk123Classes) :
    syracuseStep^[17] n < n := by sorry
