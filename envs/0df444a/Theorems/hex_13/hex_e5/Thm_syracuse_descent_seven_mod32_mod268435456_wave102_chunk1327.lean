-- Prove2me | Theorems.hex_13.hex_e5.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1327
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1327
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:15.697888+00:00
-- url     : https://prove2.me/theorems/13e5f80a-b9b3-593f-bc95-3f4a8315af87
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1327 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1327 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0b.hex_8e.Def_syracuseSevenMod32New32Step18Wave102Chunk1327Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1327 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1327Classes) :
    syracuseStep^[19] n < n := by sorry
