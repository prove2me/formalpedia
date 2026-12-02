-- Prove2me | Theorems.hex_05.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1576
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1576
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:55.688475+00:00
-- url     : https://prove2.me/theorems/05ed7cee-70ca-5942-add4-308a03b82c0f
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1576 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1576 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d9.hex_87.Def_syracuseSevenMod32New32Step18Wave114Chunk1576Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1576 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1576Classes) :
    syracuseStep^[19] n < n := by sorry
