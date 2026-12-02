-- Prove2me | Theorems.hex_00.hex_ad.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk176
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk176
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:11.365918+00:00
-- url     : https://prove2.me/theorems/00ad5d74-13df-5b12-9fea-4270a39d142c
-- title:
--   Syracuse 15-step descent, wave 18 chunk 176 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 176 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ff.hex_1e.Def_syracuseSevenMod32New28Step16Wave18Chunk176Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk176 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk176Classes) :
    syracuseStep^[17] n < n := by sorry
