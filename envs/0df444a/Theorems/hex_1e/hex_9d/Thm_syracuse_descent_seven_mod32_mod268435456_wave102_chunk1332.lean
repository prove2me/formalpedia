-- Prove2me | Theorems.hex_1e.hex_9d.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1332
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1332
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:15.293656+00:00
-- url     : https://prove2.me/theorems/1e9da3f9-344c-5831-837c-ab8361484a84
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1332 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1332 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_55.Def_syracuseSevenMod32New32Step18Wave102Chunk1332Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1332 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1332Classes) :
    syracuseStep^[19] n < n := by sorry
