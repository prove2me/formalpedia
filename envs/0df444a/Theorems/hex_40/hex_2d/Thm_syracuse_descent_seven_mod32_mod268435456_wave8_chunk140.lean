-- Prove2me | Theorems.hex_40.hex_2d.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk140
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk140
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:13.094521+00:00
-- url     : https://prove2.me/theorems/402dec4a-7ee8-5a71-9307-e4a949b29097
-- title:
--   Syracuse 15-step descent, wave 8 chunk 140 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 140 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ea.hex_28.Def_syracuseSevenMod32New28Step14Wave8Chunk140Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk140 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk140Classes) :
    syracuseStep^[15] n < n := by sorry
