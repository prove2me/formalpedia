-- Prove2me | Theorems.hex_12.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk230
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk230
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:05.721056+00:00
-- url     : https://prove2.me/theorems/125a77ac-c6a3-5a38-ac86-2e09ba592279
-- title:
--   Syracuse 15-step descent, wave 31 chunk 230 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 230 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e6.hex_41.Def_syracuseSevenMod32New30Step14Wave31Chunk230Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk230 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk230Classes) :
    syracuseStep^[15] n < n := by sorry
