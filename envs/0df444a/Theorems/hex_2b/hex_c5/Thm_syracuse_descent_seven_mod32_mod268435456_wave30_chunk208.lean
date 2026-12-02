-- Prove2me | Theorems.hex_2b.hex_c5.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk208
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk208
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:23.265881+00:00
-- url     : https://prove2.me/theorems/2bc57a97-93c1-5c92-b751-23e6d3d5f9b3
-- title:
--   Syracuse 15-step descent, wave 30 chunk 208 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 208 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_82.hex_45.Def_syracuseSevenMod32New30Step14Wave30Chunk208Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk208 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk208Classes) :
    syracuseStep^[15] n < n := by sorry
