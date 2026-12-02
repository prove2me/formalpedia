-- Prove2me | Theorems.hex_08.hex_34.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk130
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk130
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:12.0392+00:00
-- url     : https://prove2.me/theorems/08343578-fb66-5cee-b999-addd0376e395
-- title:
--   Syracuse 15-step descent, wave 8 chunk 130 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 130 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6d.hex_4b.Def_syracuseSevenMod32New28Step14Wave8Chunk130Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk130 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk130Classes) :
    syracuseStep^[15] n < n := by sorry
