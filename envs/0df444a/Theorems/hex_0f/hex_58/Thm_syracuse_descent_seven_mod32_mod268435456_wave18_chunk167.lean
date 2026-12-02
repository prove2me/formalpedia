-- Prove2me | Theorems.hex_0f.hex_58.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk167
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk167
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:10.515788+00:00
-- url     : https://prove2.me/theorems/0f588f97-01ba-5964-a0e8-445cb02c2410
-- title:
--   Syracuse 15-step descent, wave 18 chunk 167 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 167 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ac.hex_65.Def_syracuseSevenMod32New28Step16Wave18Chunk167Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk167 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk167Classes) :
    syracuseStep^[17] n < n := by sorry
