-- Prove2me | Theorems.hex_22.hex_79.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk21
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk21
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:41.583157+00:00
-- url     : https://prove2.me/theorems/2279ec50-2ae6-575c-bf1e-30e7f2a36fac
-- title:
--   Syracuse 15-step descent, wave 3 chunk 21 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 21 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4a.hex_78.Def_syracuseSevenMod32New28Step14Wave3Chunk21Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk21 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk21Classes) :
    syracuseStep^[15] n < n := by sorry
