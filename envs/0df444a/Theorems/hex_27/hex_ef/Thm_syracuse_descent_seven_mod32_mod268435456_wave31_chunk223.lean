-- Prove2me | Theorems.hex_27.hex_ef.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk223
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk223
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:04.656214+00:00
-- url     : https://prove2.me/theorems/27eff726-7175-5555-85c4-8560961ced87
-- title:
--   Syracuse 15-step descent, wave 31 chunk 223 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 223 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_04.hex_89.Def_syracuseSevenMod32New30Step14Wave31Chunk223Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk223 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk223Classes) :
    syracuseStep^[15] n < n := by sorry
