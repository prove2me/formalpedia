-- Prove2me | Theorems.hex_27.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk147
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk147
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.108795+00:00
-- url     : https://prove2.me/theorems/27943993-5525-5107-a8e0-affea3e8c8d1
-- title:
--   Syracuse 15-step descent, wave 9 chunk 147 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 147 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f5.hex_69.Def_syracuseSevenMod32New28Step14Wave9Chunk147Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk147 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk147Classes) :
    syracuseStep^[15] n < n := by sorry
