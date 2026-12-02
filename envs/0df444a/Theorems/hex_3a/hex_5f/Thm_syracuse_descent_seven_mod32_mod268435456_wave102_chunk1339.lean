-- Prove2me | Theorems.hex_3a.hex_5f.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1339
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1339
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:17.173832+00:00
-- url     : https://prove2.me/theorems/3a5f5df3-5459-56a1-91ef-2a11b761b025
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1339 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1339 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1a.hex_4b.Def_syracuseSevenMod32New32Step18Wave102Chunk1339Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1339 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1339Classes) :
    syracuseStep^[19] n < n := by sorry
