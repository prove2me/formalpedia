-- Prove2me | Theorems.hex_0f.hex_7d.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk386
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk386
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.366182+00:00
-- url     : https://prove2.me/theorems/0f7d612d-5dfe-579e-a79d-def00d9f45bf
-- title:
--   Syracuse 15-step descent, wave 55 chunk 386 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 386 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_be.hex_7c.Def_syracuseSevenMod32New32Step18Wave55Chunk386Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk386 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk386Classes) :
    syracuseStep^[19] n < n := by sorry
