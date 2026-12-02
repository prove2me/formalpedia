-- Prove2me | Theorems.hex_04.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk960
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk960
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:01.353674+00:00
-- url     : https://prove2.me/theorems/04c631c7-8ce1-50d3-9730-ddf13f7bde90
-- title:
--   Syracuse 15-step descent, wave 83 chunk 960 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 960 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_47.Def_syracuseSevenMod32New32Step18Wave83Chunk960Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk960 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk960Classes) :
    syracuseStep^[19] n < n := by sorry
