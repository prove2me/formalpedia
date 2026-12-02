-- Prove2me | Theorems.hex_01.hex_d0.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk220
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk220
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:22:01.04179+00:00
-- url     : https://prove2.me/theorems/01d0f3a5-e768-59a5-be28-8479c610ab73
-- title:
--   Syracuse 15-step descent, wave 46 chunk 220 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 220 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7a.hex_f6.Def_syracuseSevenMod32New32Step18Wave46Chunk220Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk220 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk220Classes) :
    syracuseStep^[19] n < n := by sorry
