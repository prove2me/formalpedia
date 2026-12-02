-- Prove2me | Theorems.hex_11.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk232
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk232
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:06.36171+00:00
-- url     : https://prove2.me/theorems/11203281-eca8-59c3-a731-485b6f810faa
-- title:
--   Syracuse 15-step descent, wave 31 chunk 232 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 232 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a9.hex_31.Def_syracuseSevenMod32New30Step14Wave31Chunk232Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk232 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk232Classes) :
    syracuseStep^[15] n < n := by sorry
