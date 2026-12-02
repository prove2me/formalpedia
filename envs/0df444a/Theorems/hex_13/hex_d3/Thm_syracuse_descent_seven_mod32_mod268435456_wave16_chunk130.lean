-- Prove2me | Theorems.hex_13.hex_d3.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk130
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk130
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.601049+00:00
-- url     : https://prove2.me/theorems/13d30f35-223d-5085-89fd-9c9b3b13f45d
-- title:
--   Syracuse 15-step descent, wave 16 chunk 130 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 130 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_44.hex_2e.Def_syracuseSevenMod32New28Step16Wave16Chunk130Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk130 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk130Classes) :
    syracuseStep^[17] n < n := by sorry
