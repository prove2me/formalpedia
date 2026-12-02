-- Prove2me | Theorems.hex_33.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk19
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk19
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:28.067272+00:00
-- url     : https://prove2.me/theorems/3317cbaa-dc49-5cf4-839b-93965db6fb5a
-- title:
--   Syracuse 15-step descent, wave 10 chunk 19 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 19 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5d.hex_82.Def_syracuseSevenMod32New28Step16Wave10Chunk19Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk19 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk19Classes) :
    syracuseStep^[17] n < n := by sorry
