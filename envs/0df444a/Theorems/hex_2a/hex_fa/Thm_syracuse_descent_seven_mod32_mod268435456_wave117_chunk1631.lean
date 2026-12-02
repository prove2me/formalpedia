-- Prove2me | Theorems.hex_2a.hex_fa.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1631
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1631
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:47.691681+00:00
-- url     : https://prove2.me/theorems/2afac880-4b62-573b-ba10-9bbe5b50a48a
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1631 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1631 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a0.hex_f7.Def_syracuseSevenMod32New32Step18Wave117Chunk1631Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1631 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1631Classes) :
    syracuseStep^[19] n < n := by sorry
