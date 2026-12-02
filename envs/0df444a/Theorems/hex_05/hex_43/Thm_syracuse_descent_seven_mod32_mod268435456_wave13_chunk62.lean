-- Prove2me | Theorems.hex_05.hex_43.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk62
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk62
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:33.46781+00:00
-- url     : https://prove2.me/theorems/0543de93-60cd-554f-9f04-ea70c55de59a
-- title:
--   Syracuse 15-step descent, wave 13 chunk 62 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 62 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_25.hex_75.Def_syracuseSevenMod32New28Step16Wave13Chunk62Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk62 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk62Classes) :
    syracuseStep^[17] n < n := by sorry
