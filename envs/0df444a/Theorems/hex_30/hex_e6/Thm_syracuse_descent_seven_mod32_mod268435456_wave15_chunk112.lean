-- Prove2me | Theorems.hex_30.hex_e6.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk112
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk112
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.604866+00:00
-- url     : https://prove2.me/theorems/30e61b08-2b29-5ea1-9a32-8d47d2ba28e9
-- title:
--   Syracuse 15-step descent, wave 15 chunk 112 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 112 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7f.hex_77.Def_syracuseSevenMod32New28Step16Wave15Chunk112Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk112 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk112Classes) :
    syracuseStep^[17] n < n := by sorry
