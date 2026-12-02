-- Prove2me | Theorems.hex_46.hex_4f.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk156
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk156
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.963155+00:00
-- url     : https://prove2.me/theorems/464f7aed-6d18-5b78-987c-f76edaffd9b4
-- title:
--   Syracuse 15-step descent, wave 27 chunk 156 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 156 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a7.hex_36.Def_syracuseSevenMod32New30Step14Wave27Chunk156Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk156 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk156Classes) :
    syracuseStep^[15] n < n := by sorry
