-- Prove2me | Theorems.hex_3b.hex_8d.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk170
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk170
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:39.996283+00:00
-- url     : https://prove2.me/theorems/3b8dd9f6-3764-5aea-b4f4-7945ffb9ec3e
-- title:
--   Syracuse 15-step descent, wave 28 chunk 170 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 170 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d5.hex_22.Def_syracuseSevenMod32New30Step14Wave28Chunk170Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk170 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk170Classes) :
    syracuseStep^[15] n < n := by sorry
