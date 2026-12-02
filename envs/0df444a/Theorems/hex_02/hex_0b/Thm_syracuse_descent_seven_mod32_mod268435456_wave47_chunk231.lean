-- Prove2me | Theorems.hex_02.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk231
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk231
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:37.392468+00:00
-- url     : https://prove2.me/theorems/020b2937-4659-56e1-9bc4-caccadd8c360
-- title:
--   Syracuse 15-step descent, wave 47 chunk 231 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 231 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_62.hex_30.Def_syracuseSevenMod32New32Step18Wave47Chunk231Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk231 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk231Classes) :
    syracuseStep^[19] n < n := by sorry
