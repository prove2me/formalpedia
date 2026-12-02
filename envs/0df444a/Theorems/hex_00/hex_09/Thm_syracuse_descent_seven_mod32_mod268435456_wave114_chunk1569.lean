-- Prove2me | Theorems.hex_00.hex_09.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1569
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1569
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:54.484911+00:00
-- url     : https://prove2.me/theorems/0009f05d-6263-55d1-824a-650d62c2484f
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1569 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1569 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2a.hex_b7.Def_syracuseSevenMod32New32Step18Wave114Chunk1569Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1569 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1569Classes) :
    syracuseStep^[19] n < n := by sorry
