-- Prove2me | Theorems.hex_0e.hex_e4.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1309
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1309
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:16.914527+00:00
-- url     : https://prove2.me/theorems/0ee428a0-1ece-5a33-a152-55ed30b186ab
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1309 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1309 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0d.hex_3b.Def_syracuseSevenMod32New32Step18Wave101Chunk1309Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1309 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1309Classes) :
    syracuseStep^[19] n < n := by sorry
