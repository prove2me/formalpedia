-- Prove2me | Theorems.hex_32.hex_e4.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk203
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk203
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:21:59.381897+00:00
-- url     : https://prove2.me/theorems/32e4999e-4083-5055-ada3-5fa9247098ef
-- title:
--   Syracuse 15-step descent, wave 46 chunk 203 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 203 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_84.Def_syracuseSevenMod32New32Step18Wave46Chunk203Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk203 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk203Classes) :
    syracuseStep^[19] n < n := by sorry
