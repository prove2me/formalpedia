-- Prove2me | Theorems.hex_15.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk209
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk209
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:22:00.229602+00:00
-- url     : https://prove2.me/theorems/150bcf8d-d313-5009-a1ae-c98b6a70b2a9
-- title:
--   Syracuse 15-step descent, wave 46 chunk 209 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 209 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0c.hex_c9.Def_syracuseSevenMod32New32Step18Wave46Chunk209Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk209 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk209Classes) :
    syracuseStep^[19] n < n := by sorry
