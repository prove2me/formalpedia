-- Prove2me | Theorems.hex_2d.hex_ac.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk120
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk120
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:29.420277+00:00
-- url     : https://prove2.me/theorems/2dacef22-7510-515d-8aec-9bb1bd73e413
-- title:
--   Syracuse 15-step descent, wave 15 chunk 120 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 120 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_30.Def_syracuseSevenMod32New28Step16Wave15Chunk120Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk120 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk120Classes) :
    syracuseStep^[17] n < n := by sorry
