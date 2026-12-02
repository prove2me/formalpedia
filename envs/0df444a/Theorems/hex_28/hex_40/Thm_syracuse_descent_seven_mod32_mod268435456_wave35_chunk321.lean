-- Prove2me | Theorems.hex_28.hex_40.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk321
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk321
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:27.085192+00:00
-- url     : https://prove2.me/theorems/2840d3c6-621d-5295-8d99-6899e7c766a0
-- title:
--   Syracuse 15-step descent, wave 35 chunk 321 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 321 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_f2.Def_syracuseSevenMod32New30Step14Wave35Chunk321Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk321 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk321Classes) :
    syracuseStep^[15] n < n := by sorry
