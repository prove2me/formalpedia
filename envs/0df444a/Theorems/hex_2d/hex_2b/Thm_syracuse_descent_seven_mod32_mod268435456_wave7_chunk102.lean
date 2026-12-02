-- Prove2me | Theorems.hex_2d.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk102
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk102
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:37.357444+00:00
-- url     : https://prove2.me/theorems/2d2b9723-f6f5-5054-b8e6-7fb7cbadc436
-- title:
--   Syracuse 15-step descent, wave 7 chunk 102 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 102 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fc.hex_fd.Def_syracuseSevenMod32New28Step14Wave7Chunk102Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk102 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk102Classes) :
    syracuseStep^[15] n < n := by sorry
