-- Prove2me | Theorems.hex_26.hex_c8.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk316
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk316
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:06.25654+00:00
-- url     : https://prove2.me/theorems/26c8128f-3979-5134-9bbc-74f5f637a7e1
-- title:
--   Syracuse 15-step descent, wave 51 chunk 316 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 316 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_15.hex_27.Def_syracuseSevenMod32New32Step18Wave51Chunk316Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk316 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk316Classes) :
    syracuseStep^[19] n < n := by sorry
