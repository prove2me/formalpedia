-- Prove2me | Theorems.hex_04.hex_31.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk38
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk38
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:57.535176+00:00
-- url     : https://prove2.me/theorems/04310f17-3e62-5ab4-9cc3-1f3cffcbb50d
-- title:
--   Syracuse 15-step descent, wave 21 chunk 38 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 38 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d9.hex_b0.Def_syracuseSevenMod32New30Step14Wave21Chunk38Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk38 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk38Classes) :
    syracuseStep^[15] n < n := by sorry
