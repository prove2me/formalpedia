-- Prove2me | Theorems.hex_09.hex_ea.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk118
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk118
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:39.08838+00:00
-- url     : https://prove2.me/theorems/09ea4a58-13e8-5f4d-a4ed-43957ff1ee3d
-- title:
--   Syracuse 15-step descent, wave 7 chunk 118 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 118 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bc.hex_e2.Def_syracuseSevenMod32New28Step14Wave7Chunk118Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk118 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk118Classes) :
    syracuseStep^[15] n < n := by sorry
