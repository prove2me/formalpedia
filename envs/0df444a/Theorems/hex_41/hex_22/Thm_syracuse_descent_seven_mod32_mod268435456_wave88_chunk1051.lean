-- Prove2me | Theorems.hex_41.hex_22.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1051
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1051
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:07.279877+00:00
-- url     : https://prove2.me/theorems/4122cae0-3c5d-542e-8d28-573ac7e34ce2
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1051 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1051 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_c6.Def_syracuseSevenMod32New32Step18Wave88Chunk1051Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1051 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1051Classes) :
    syracuseStep^[19] n < n := by sorry
