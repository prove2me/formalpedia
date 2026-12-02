-- Prove2me | Theorems.hex_1c.hex_be.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk222
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk222
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:04.658214+00:00
-- url     : https://prove2.me/theorems/1cbe090c-47a7-5646-9c4e-5f953f3e2eb6
-- title:
--   Syracuse 15-step descent, wave 31 chunk 222 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 222 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_4f.Def_syracuseSevenMod32New30Step14Wave31Chunk222Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk222 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk222Classes) :
    syracuseStep^[15] n < n := by sorry
