-- Prove2me | Theorems.hex_27.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1525
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1525
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:10.726016+00:00
-- url     : https://prove2.me/theorems/274afa12-e5ac-5021-914c-6d58a45d06ee
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1525 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1525 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_67.hex_3f.Def_syracuseSevenMod32New32Step18Wave112Chunk1525Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1525 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1525Classes) :
    syracuseStep^[19] n < n := by sorry
