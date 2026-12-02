-- Prove2me | Theorems.hex_30.hex_5e.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk153
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk153
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.752654+00:00
-- url     : https://prove2.me/theorems/305e396d-9d56-5bd8-8e39-ac92dd4534c6
-- title:
--   Syracuse 15-step descent, wave 27 chunk 153 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 153 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d8.hex_d0.Def_syracuseSevenMod32New30Step14Wave27Chunk153Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk153 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk153Classes) :
    syracuseStep^[15] n < n := by sorry
