-- Prove2me | Theorems.hex_2b.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk121
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk121
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:10.811162+00:00
-- url     : https://prove2.me/theorems/2bd97b9c-6d52-590b-bce6-318681404a51
-- title:
--   Syracuse 15-step descent, wave 8 chunk 121 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 121 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_19.hex_c6.Def_syracuseSevenMod32New28Step14Wave8Chunk121Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk121 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk121Classes) :
    syracuseStep^[15] n < n := by sorry
