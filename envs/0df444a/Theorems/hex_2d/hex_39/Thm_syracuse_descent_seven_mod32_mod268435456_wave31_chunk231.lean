-- Prove2me | Theorems.hex_2d.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk231
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk231
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:06.096153+00:00
-- url     : https://prove2.me/theorems/2d39e238-72fb-5732-856f-3ad8a223c6af
-- title:
--   Syracuse 15-step descent, wave 31 chunk 231 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 231 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_96.Def_syracuseSevenMod32New30Step14Wave31Chunk231Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk231 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk231Classes) :
    syracuseStep^[15] n < n := by sorry
