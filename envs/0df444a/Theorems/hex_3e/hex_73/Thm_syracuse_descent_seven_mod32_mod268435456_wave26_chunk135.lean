-- Prove2me | Theorems.hex_3e.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk135
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk135
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:37.380857+00:00
-- url     : https://prove2.me/theorems/3e7390d1-1aa0-5477-9541-09df38fefbf5
-- title:
--   Syracuse 15-step descent, wave 26 chunk 135 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 135 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0d.hex_d3.Def_syracuseSevenMod32New30Step14Wave26Chunk135Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk135 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk135Classes) :
    syracuseStep^[15] n < n := by sorry
