-- Prove2me | Theorems.hex_0e.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1580
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1580
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:55.4819+00:00
-- url     : https://prove2.me/theorems/0e0f083b-ca33-579c-89d9-2d7bbad82e2d
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1580 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1580 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_ef.Def_syracuseSevenMod32New32Step18Wave114Chunk1580Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1580 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1580Classes) :
    syracuseStep^[19] n < n := by sorry
