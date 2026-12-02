-- Prove2me | Theorems.hex_17.hex_0e.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1635
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1635
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:47.973941+00:00
-- url     : https://prove2.me/theorems/170e4915-9ebc-52ad-8bda-9cd2d7be3263
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1635 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1635 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f2.hex_a0.Def_syracuseSevenMod32New32Step18Wave117Chunk1635Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1635 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1635Classes) :
    syracuseStep^[19] n < n := by sorry
