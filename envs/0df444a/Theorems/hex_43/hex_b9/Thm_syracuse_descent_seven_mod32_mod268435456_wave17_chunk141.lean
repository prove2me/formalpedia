-- Prove2me | Theorems.hex_43.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk141
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk141
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:54.896311+00:00
-- url     : https://prove2.me/theorems/43b90f19-45ca-54c3-ab42-1ae02633e010
-- title:
--   Syracuse 15-step descent, wave 17 chunk 141 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 141 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_92.Def_syracuseSevenMod32New28Step16Wave17Chunk141Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk141 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk141Classes) :
    syracuseStep^[17] n < n := by sorry
