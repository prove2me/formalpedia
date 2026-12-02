-- Prove2me | Theorems.hex_22.hex_15.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk47
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk47
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:15.565457+00:00
-- url     : https://prove2.me/theorems/22154203-5463-54b6-bee3-2dcae0c3493f
-- title:
--   Syracuse 15-step descent, wave 4 chunk 47 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 47 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6a.hex_8f.Def_syracuseSevenMod32New28Step14Wave4Chunk47Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk47 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk47Classes) :
    syracuseStep^[15] n < n := by sorry
