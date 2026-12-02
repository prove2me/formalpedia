-- Prove2me | Theorems.hex_17.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk512
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk512
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:02.37152+00:00
-- url     : https://prove2.me/theorems/17656d45-3c4c-5f5a-b4d8-3c84efd6a824
-- title:
--   Syracuse 15-step descent, wave 61 chunk 512 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 512 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_7e.Def_syracuseSevenMod32New32Step18Wave61Chunk512Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk512 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk512Classes) :
    syracuseStep^[19] n < n := by sorry
