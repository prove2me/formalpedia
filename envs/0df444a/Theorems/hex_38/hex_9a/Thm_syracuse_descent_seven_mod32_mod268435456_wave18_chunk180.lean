-- Prove2me | Theorems.hex_38.hex_9a.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk180
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk180
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:11.979019+00:00
-- url     : https://prove2.me/theorems/389a2b9e-0706-5540-b520-71ebbd09856c
-- title:
--   Syracuse 15-step descent, wave 18 chunk 180 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 180 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_bb.Def_syracuseSevenMod32New28Step16Wave18Chunk180Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk180 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk180Classes) :
    syracuseStep^[17] n < n := by sorry
