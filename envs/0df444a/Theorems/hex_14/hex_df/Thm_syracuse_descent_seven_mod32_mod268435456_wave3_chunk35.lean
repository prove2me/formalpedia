-- Prove2me | Theorems.hex_14.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk35
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk35
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:42.174731+00:00
-- url     : https://prove2.me/theorems/14dfc670-9dd0-576b-b37c-77f8e117954c
-- title:
--   Syracuse 15-step descent, wave 3 chunk 35 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 35 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_32.hex_fb.Def_syracuseSevenMod32New28Step14Wave3Chunk35Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk35 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk35Classes) :
    syracuseStep^[15] n < n := by sorry
