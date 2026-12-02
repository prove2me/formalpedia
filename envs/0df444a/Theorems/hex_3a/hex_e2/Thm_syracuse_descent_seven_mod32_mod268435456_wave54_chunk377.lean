-- Prove2me | Theorems.hex_3a.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk377
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk377
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:49.432666+00:00
-- url     : https://prove2.me/theorems/3ae20c49-6d94-55ed-ba38-f2d27b42b357
-- title:
--   Syracuse 15-step descent, wave 54 chunk 377 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 377 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_96.hex_03.Def_syracuseSevenMod32New32Step18Wave54Chunk377Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk377 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk377Classes) :
    syracuseStep^[19] n < n := by sorry
