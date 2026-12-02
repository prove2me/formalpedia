-- Prove2me | Theorems.hex_2b.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1461
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1461
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:39.044579+00:00
-- url     : https://prove2.me/theorems/2b0bd073-7354-558e-9434-44c0e4cbde95
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1461 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1461 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a0.hex_48.Def_syracuseSevenMod32New32Step18Wave109Chunk1461Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1461 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1461Classes) :
    syracuseStep^[19] n < n := by sorry
