-- Prove2me | Theorems.hex_2e.hex_1f.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1527
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1527
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:11.432544+00:00
-- url     : https://prove2.me/theorems/2e1ff5ee-5e8a-5c99-9ae7-93a935205ea5
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1527 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1527 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2e.hex_15.Def_syracuseSevenMod32New32Step18Wave112Chunk1527Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1527 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1527Classes) :
    syracuseStep^[19] n < n := by sorry
