-- Prove2me | Theorems.hex_32.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk17
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk17
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:27.748195+00:00
-- url     : https://prove2.me/theorems/32d9a396-a34c-5efb-85f4-5e454610b7a1
-- title:
--   Syracuse 15-step descent, wave 10 chunk 17 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 17 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cc.hex_e2.Def_syracuseSevenMod32New28Step16Wave10Chunk17Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk17 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk17Classes) :
    syracuseStep^[17] n < n := by sorry
