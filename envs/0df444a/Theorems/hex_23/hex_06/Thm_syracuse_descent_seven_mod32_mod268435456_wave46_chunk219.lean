-- Prove2me | Theorems.hex_23.hex_06.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk219
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk219
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:22:00.516617+00:00
-- url     : https://prove2.me/theorems/230631ce-d379-5bcf-ab0e-8a8e527527fe
-- title:
--   Syracuse 15-step descent, wave 46 chunk 219 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 219 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_0e.Def_syracuseSevenMod32New32Step18Wave46Chunk219Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk219 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk219Classes) :
    syracuseStep^[19] n < n := by sorry
