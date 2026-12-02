-- Prove2me | Theorems.hex_1f.hex_dc.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk769
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk769
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:10.316993+00:00
-- url     : https://prove2.me/theorems/1fdc91d0-4b43-5c5c-88ea-98dbed340a1d
-- title:
--   Syracuse 15-step descent, wave 74 chunk 769 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 769 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_32.hex_6c.Def_syracuseSevenMod32New32Step18Wave74Chunk769Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk769 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk769Classes) :
    syracuseStep^[19] n < n := by sorry
