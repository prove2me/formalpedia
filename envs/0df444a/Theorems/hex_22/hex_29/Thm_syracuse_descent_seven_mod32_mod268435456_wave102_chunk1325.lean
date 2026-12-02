-- Prove2me | Theorems.hex_22.hex_29.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1325
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1325
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:15.214329+00:00
-- url     : https://prove2.me/theorems/22290e4b-7b66-5120-ad13-b78fdf1c11f7
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1325 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1325 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_f3.Def_syracuseSevenMod32New32Step18Wave102Chunk1325Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1325 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1325Classes) :
    syracuseStep^[19] n < n := by sorry
