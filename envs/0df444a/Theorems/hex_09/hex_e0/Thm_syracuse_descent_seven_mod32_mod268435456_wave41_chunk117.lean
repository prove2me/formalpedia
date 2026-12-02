-- Prove2me | Theorems.hex_09.hex_e0.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk117
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk117
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:03.749746+00:00
-- url     : https://prove2.me/theorems/09e06147-dae5-5089-bc57-a12f255c60d4
-- title:
--   Syracuse 15-step descent, wave 41 chunk 117 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 117 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_34.hex_f4.Def_syracuseSevenMod32New32Step18Wave41Chunk117Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk117 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk117Classes) :
    syracuseStep^[19] n < n := by sorry
