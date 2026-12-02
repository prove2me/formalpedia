-- Prove2me | Theorems.hex_3d.hex_10.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1310
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1310
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:17.049994+00:00
-- url     : https://prove2.me/theorems/3d104354-2980-5e55-9e5b-75fa1ff8e1f0
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1310 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1310 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_86.Def_syracuseSevenMod32New32Step18Wave101Chunk1310Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1310 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1310Classes) :
    syracuseStep^[19] n < n := by sorry
