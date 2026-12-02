-- Prove2me | Theorems.hex_21.hex_9a.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk132
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk132
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:12.123191+00:00
-- url     : https://prove2.me/theorems/219ab4b9-c94a-5a39-be5d-2b4488d665e0
-- title:
--   Syracuse 15-step descent, wave 16 chunk 132 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 132 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_eb.hex_99.Def_syracuseSevenMod32New28Step16Wave16Chunk132Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk132 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk132Classes) :
    syracuseStep^[17] n < n := by sorry
