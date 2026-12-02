-- Prove2me | Theorems.hex_3f.hex_b0.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk179
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk179
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:40.880878+00:00
-- url     : https://prove2.me/theorems/3fb09016-8e36-5550-83ef-a98f1481c74c
-- title:
--   Syracuse 15-step descent, wave 28 chunk 179 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 179 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_1d.Def_syracuseSevenMod32New30Step14Wave28Chunk179Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk179 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk179Classes) :
    syracuseStep^[15] n < n := by sorry
