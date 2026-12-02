-- Prove2me | Theorems.hex_1a.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk777
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk777
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:10.849133+00:00
-- url     : https://prove2.me/theorems/1a944475-918d-521c-b69d-85103fa4d483
-- title:
--   Syracuse 15-step descent, wave 74 chunk 777 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 777 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9d.hex_b5.Def_syracuseSevenMod32New32Step18Wave74Chunk777Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk777 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk777Classes) :
    syracuseStep^[19] n < n := by sorry
