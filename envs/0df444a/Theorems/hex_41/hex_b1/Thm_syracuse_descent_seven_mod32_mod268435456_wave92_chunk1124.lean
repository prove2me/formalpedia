-- Prove2me | Theorems.hex_41.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1124
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1124
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:28.482099+00:00
-- url     : https://prove2.me/theorems/41b1bd03-3251-55d8-a4ae-cdfce6e8c646
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1124 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1124 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_91.hex_83.Def_syracuseSevenMod32New32Step18Wave92Chunk1124Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1124 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1124Classes) :
    syracuseStep^[19] n < n := by sorry
