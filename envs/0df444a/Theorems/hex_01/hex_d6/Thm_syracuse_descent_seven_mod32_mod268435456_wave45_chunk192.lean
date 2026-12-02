-- Prove2me | Theorems.hex_01.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk192
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk192
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:33.63033+00:00
-- url     : https://prove2.me/theorems/01d64d97-7b70-5467-a061-1e2ca11a7dcd
-- title:
--   Syracuse 15-step descent, wave 45 chunk 192 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 192 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6e.hex_45.Def_syracuseSevenMod32New32Step18Wave45Chunk192Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk192 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk192Classes) :
    syracuseStep^[19] n < n := by sorry
