-- Prove2me | Theorems.hex_1b.hex_61.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk98
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk98
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:18.227945+00:00
-- url     : https://prove2.me/theorems/1b619bdd-b086-564a-8fb4-521dc17ec134
-- title:
--   Syracuse 15-step descent, wave 6 chunk 98 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 98 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_37.hex_0f.Def_syracuseSevenMod32New28Step14Wave6Chunk98Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk98 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk98Classes) :
    syracuseStep^[15] n < n := by sorry
