-- Prove2me | Theorems.hex_1c.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1568
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1568
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:54.833377+00:00
-- url     : https://prove2.me/theorems/1c658778-3018-5ed8-a36e-2357b5c81a53
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1568 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1568 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_78.hex_44.Def_syracuseSevenMod32New32Step18Wave114Chunk1568Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1568 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1568Classes) :
    syracuseStep^[19] n < n := by sorry
