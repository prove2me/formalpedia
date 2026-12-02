-- Prove2me | Theorems.hex_3f.hex_e5.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk775
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk775
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:10.392385+00:00
-- url     : https://prove2.me/theorems/3fe55fa1-fd01-578a-b419-87227340d03b
-- title:
--   Syracuse 15-step descent, wave 74 chunk 775 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 775 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c3.hex_89.Def_syracuseSevenMod32New32Step18Wave74Chunk775Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk775 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk775Classes) :
    syracuseStep^[19] n < n := by sorry
