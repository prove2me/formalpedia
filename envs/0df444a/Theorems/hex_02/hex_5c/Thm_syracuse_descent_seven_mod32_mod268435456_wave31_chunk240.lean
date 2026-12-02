-- Prove2me | Theorems.hex_02.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk240
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk240
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:07.3301+00:00
-- url     : https://prove2.me/theorems/025c100b-889f-5a80-92b5-7210cc78b2f0
-- title:
--   Syracuse 15-step descent, wave 31 chunk 240 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 240 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_72.Def_syracuseSevenMod32New30Step14Wave31Chunk240Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk240 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk240Classes) :
    syracuseStep^[15] n < n := by sorry
