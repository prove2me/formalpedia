-- Prove2me | Theorems.hex_16.hex_27.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk09
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk09
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:27.148695+00:00
-- url     : https://prove2.me/theorems/162792b2-6dbf-580b-b605-f3fbd2e924b6
-- title:
--   Syracuse 15-step descent, wave 10 chunk 9 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 9 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d0.hex_b6.Def_syracuseSevenMod32New28Step16Wave10Chunk09Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk09 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk09Classes) :
    syracuseStep^[17] n < n := by sorry
