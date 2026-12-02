-- Prove2me | Theorems.hex_2d.hex_59.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk166
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk166
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:39.765429+00:00
-- url     : https://prove2.me/theorems/2d59c752-15b2-5d1d-a5af-5156299b6821
-- title:
--   Syracuse 15-step descent, wave 28 chunk 166 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 166 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c6.hex_4a.Def_syracuseSevenMod32New30Step14Wave28Chunk166Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk166 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk166Classes) :
    syracuseStep^[15] n < n := by sorry
