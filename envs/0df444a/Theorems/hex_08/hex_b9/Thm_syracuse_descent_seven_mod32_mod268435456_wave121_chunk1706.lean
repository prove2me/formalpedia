-- Prove2me | Theorems.hex_08.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1706
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1706
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:43.289712+00:00
-- url     : https://prove2.me/theorems/08b9ed48-d254-5b9b-9563-3dade051426c
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1706 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1706 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_95.Def_syracuseSevenMod32New32Step18Wave121Chunk1706Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1706 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1706Classes) :
    syracuseStep^[19] n < n := by sorry
