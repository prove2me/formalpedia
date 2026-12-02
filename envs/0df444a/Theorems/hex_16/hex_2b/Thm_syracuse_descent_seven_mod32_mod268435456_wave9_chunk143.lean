-- Prove2me | Theorems.hex_16.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk143
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk143
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:42.990575+00:00
-- url     : https://prove2.me/theorems/162b6c72-0c65-526c-b172-4f7678fb70c0
-- title:
--   Syracuse 15-step descent, wave 9 chunk 143 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 143 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_e0.Def_syracuseSevenMod32New28Step14Wave9Chunk143Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk143 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk143Classes) :
    syracuseStep^[15] n < n := by sorry
