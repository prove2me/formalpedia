-- Prove2me | Theorems.hex_15.hex_19.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1607
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1607
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:16.445939+00:00
-- url     : https://prove2.me/theorems/15191c6f-eae5-57b2-b245-9ec1efd21d3d
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1607 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1607 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_be.hex_c6.Def_syracuseSevenMod32New32Step18Wave116Chunk1607Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1607 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1607Classes) :
    syracuseStep^[19] n < n := by sorry
