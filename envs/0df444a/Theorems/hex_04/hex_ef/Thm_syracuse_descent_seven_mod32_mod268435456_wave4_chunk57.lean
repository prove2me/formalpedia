-- Prove2me | Theorems.hex_04.hex_ef.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk57
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk57
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:17.157407+00:00
-- url     : https://prove2.me/theorems/04ef1460-73de-5145-902b-859798c6ef84
-- title:
--   Syracuse 15-step descent, wave 4 chunk 57 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 57 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9e.hex_13.Def_syracuseSevenMod32New28Step14Wave4Chunk57Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk57 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk57Classes) :
    syracuseStep^[15] n < n := by sorry
