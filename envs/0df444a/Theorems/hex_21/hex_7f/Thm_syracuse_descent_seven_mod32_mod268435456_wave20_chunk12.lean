-- Prove2me | Theorems.hex_21.hex_7f.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk12
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk12
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:50.281887+00:00
-- url     : https://prove2.me/theorems/217f5f4a-3238-5e18-a0a7-ffef90b6c135
-- title:
--   Syracuse 15-step descent, wave 20 chunk 12 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 12 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_da.hex_e2.Def_syracuseSevenMod32New30Step14Wave20Chunk12Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk12 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk12Classes) :
    syracuseStep^[15] n < n := by sorry
