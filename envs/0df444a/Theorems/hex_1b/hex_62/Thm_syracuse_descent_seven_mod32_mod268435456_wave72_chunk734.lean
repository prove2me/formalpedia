-- Prove2me | Theorems.hex_1b.hex_62.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk734
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk734
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.386337+00:00
-- url     : https://prove2.me/theorems/1b62a477-1f55-50fd-b502-205265ba6299
-- title:
--   Syracuse 15-step descent, wave 72 chunk 734 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 734 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_fb.Def_syracuseSevenMod32New32Step18Wave72Chunk734Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk734 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk734Classes) :
    syracuseStep^[19] n < n := by sorry
