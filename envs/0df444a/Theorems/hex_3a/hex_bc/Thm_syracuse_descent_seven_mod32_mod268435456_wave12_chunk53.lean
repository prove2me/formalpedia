-- Prove2me | Theorems.hex_3a.hex_bc.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk53
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk53
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:49.975916+00:00
-- url     : https://prove2.me/theorems/3abc3f4c-856c-5733-8811-a28792d54ea7
-- title:
--   Syracuse 15-step descent, wave 12 chunk 53 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 53 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c8.hex_d7.Def_syracuseSevenMod32New28Step16Wave12Chunk53Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk53 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk53Classes) :
    syracuseStep^[17] n < n := by sorry
