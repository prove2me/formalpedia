-- Prove2me | Theorems.hex_1d.hex_24.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk256
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk256
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:56.092925+00:00
-- url     : https://prove2.me/theorems/1d2403e0-83cb-51b3-abd9-5bae224abb7f
-- title:
--   Syracuse 15-step descent, wave 32 chunk 256 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 256 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ee.hex_a0.Def_syracuseSevenMod32New30Step14Wave32Chunk256Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk256 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk256Classes) :
    syracuseStep^[15] n < n := by sorry
