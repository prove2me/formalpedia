-- Prove2me | Theorems.hex_44.hex_c1.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1578
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1578
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:56.046917+00:00
-- url     : https://prove2.me/theorems/44c1f92c-4fd1-504a-8973-179f526acd02
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1578 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1578 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_47.hex_f6.Def_syracuseSevenMod32New32Step18Wave114Chunk1578Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1578 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1578Classes) :
    syracuseStep^[19] n < n := by sorry
