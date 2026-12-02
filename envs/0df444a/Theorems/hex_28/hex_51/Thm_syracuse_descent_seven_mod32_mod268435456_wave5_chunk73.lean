-- Prove2me | Theorems.hex_28.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk73
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk73
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:08.93316+00:00
-- url     : https://prove2.me/theorems/2851581c-8c89-5657-bd1e-53fff31a3d46
-- title:
--   Syracuse 15-step descent, wave 5 chunk 73 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 73 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c4.hex_8a.Def_syracuseSevenMod32New28Step14Wave5Chunk73Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk73 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk73Classes) :
    syracuseStep^[15] n < n := by sorry
