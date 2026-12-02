-- Prove2me | Theorems.hex_2d.hex_43.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk41
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk41
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:49.297385+00:00
-- url     : https://prove2.me/theorems/2d430e00-0638-59e4-89a6-0f182cf4ff3b
-- title:
--   Syracuse 15-step descent, wave 12 chunk 41 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 41 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_96.hex_ea.Def_syracuseSevenMod32New28Step16Wave12Chunk41Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk41 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk41Classes) :
    syracuseStep^[17] n < n := by sorry
