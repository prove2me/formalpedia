-- Prove2me | Theorems.hex_3c.hex_11.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk103
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk103
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:01.974161+00:00
-- url     : https://prove2.me/theorems/3c11b265-3f36-52bf-93f1-ac5ddc5317d7
-- title:
--   Syracuse 15-step descent, wave 41 chunk 103 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 103 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a8.hex_38.Def_syracuseSevenMod32New32Step18Wave41Chunk103Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk103 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk103Classes) :
    syracuseStep^[19] n < n := by sorry
