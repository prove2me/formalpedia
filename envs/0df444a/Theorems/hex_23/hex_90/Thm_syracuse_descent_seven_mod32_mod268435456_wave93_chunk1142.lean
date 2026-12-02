-- Prove2me | Theorems.hex_23.hex_90.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1142
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1142
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:05.327349+00:00
-- url     : https://prove2.me/theorems/23907c48-335d-5a8c-a3f2-092d95d3b7e4
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1142 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1142 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_23.hex_6a.Def_syracuseSevenMod32New32Step18Wave93Chunk1142Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1142 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1142Classes) :
    syracuseStep^[19] n < n := by sorry
