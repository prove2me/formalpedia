-- Prove2me | Theorems.hex_33.hex_b2.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk59
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk59
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:17.183892+00:00
-- url     : https://prove2.me/theorems/33b21b5e-e37e-5ca9-bd44-42f97d7e101c
-- title:
--   Syracuse 15-step descent, wave 4 chunk 59 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 59 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f1.hex_e0.Def_syracuseSevenMod32New28Step14Wave4Chunk59Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk59 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk59Classes) :
    syracuseStep^[15] n < n := by sorry
