-- Prove2me | Theorems.hex_27.hex_71.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1442
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1442
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:25.995155+00:00
-- url     : https://prove2.me/theorems/27712190-a9d9-58f7-bbb6-21f6c65c97ac
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1442 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1442 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_be.hex_ab.Def_syracuseSevenMod32New32Step18Wave108Chunk1442Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1442 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1442Classes) :
    syracuseStep^[19] n < n := by sorry
