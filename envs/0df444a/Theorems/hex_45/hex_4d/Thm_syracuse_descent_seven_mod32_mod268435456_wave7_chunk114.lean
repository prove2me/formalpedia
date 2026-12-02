-- Prove2me | Theorems.hex_45.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk114
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk114
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:38.208223+00:00
-- url     : https://prove2.me/theorems/454db996-0c67-5a55-a4e8-e5a74ec563e5
-- title:
--   Syracuse 15-step descent, wave 7 chunk 114 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 114 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_20.hex_e6.Def_syracuseSevenMod32New28Step14Wave7Chunk114Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk114 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk114Classes) :
    syracuseStep^[15] n < n := by sorry
