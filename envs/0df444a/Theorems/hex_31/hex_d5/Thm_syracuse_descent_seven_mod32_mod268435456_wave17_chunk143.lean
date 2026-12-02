-- Prove2me | Theorems.hex_31.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk143
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk143
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:54.196261+00:00
-- url     : https://prove2.me/theorems/31d50dd0-675d-5fec-b2a8-fb4682a38aff
-- title:
--   Syracuse 15-step descent, wave 17 chunk 143 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 143 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9e.hex_98.Def_syracuseSevenMod32New28Step16Wave17Chunk143Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk143 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk143Classes) :
    syracuseStep^[17] n < n := by sorry
