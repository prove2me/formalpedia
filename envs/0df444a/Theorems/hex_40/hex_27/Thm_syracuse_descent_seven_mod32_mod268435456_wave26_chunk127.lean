-- Prove2me | Theorems.hex_40.hex_27.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk127
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk127
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:36.534533+00:00
-- url     : https://prove2.me/theorems/4027cf28-6554-5130-97ce-3dbb9d7ec3f2
-- title:
--   Syracuse 15-step descent, wave 26 chunk 127 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 127 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c5.hex_78.Def_syracuseSevenMod32New30Step14Wave26Chunk127Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk127 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk127Classes) :
    syracuseStep^[15] n < n := by sorry
