-- Prove2me | Theorems.hex_43.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk36
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk36
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:42.07772+00:00
-- url     : https://prove2.me/theorems/43bbdf8c-447d-553e-9d30-83c96736631f
-- title:
--   Syracuse 15-step descent, wave 3 chunk 36 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 36 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b7.hex_f4.Def_syracuseSevenMod32New28Step14Wave3Chunk36Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk36 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk36Classes) :
    syracuseStep^[15] n < n := by sorry
