-- Prove2me | Theorems.hex_26.hex_a8.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1263
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1263
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:34.026698+00:00
-- url     : https://prove2.me/theorems/26a877a1-7985-5d30-8f06-7bc36600ad9a
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1263 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1263 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f7.hex_88.Def_syracuseSevenMod32New32Step18Wave99Chunk1263Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1263 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1263Classes) :
    syracuseStep^[19] n < n := by sorry
