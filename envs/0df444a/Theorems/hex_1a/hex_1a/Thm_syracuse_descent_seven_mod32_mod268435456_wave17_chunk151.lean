-- Prove2me | Theorems.hex_1a.hex_1a.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk151
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk151
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.650511+00:00
-- url     : https://prove2.me/theorems/1a1a544e-ee60-5ced-bb7d-12da920e7216
-- title:
--   Syracuse 15-step descent, wave 17 chunk 151 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 151 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_63.hex_e3.Def_syracuseSevenMod32New28Step16Wave17Chunk151Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk151 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk151Classes) :
    syracuseStep^[17] n < n := by sorry
