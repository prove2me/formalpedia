-- Prove2me | Theorems.hex_29.hex_80.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk113
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk113
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:38.313167+00:00
-- url     : https://prove2.me/theorems/2980f95d-2baa-51ee-971d-1d83963ebae9
-- title:
--   Syracuse 15-step descent, wave 7 chunk 113 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 113 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ea.hex_eb.Def_syracuseSevenMod32New28Step14Wave7Chunk113Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk113 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk113Classes) :
    syracuseStep^[15] n < n := by sorry
