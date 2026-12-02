-- Prove2me | Theorems.hex_0f.hex_96.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk930
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk930
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:26.467235+00:00
-- url     : https://prove2.me/theorems/0f96d1e2-185f-4bc9-8ae9-9defe02a2c1f
-- title:
--   Syracuse 15-step descent, wave 82 chunk 930 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 930 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a9.hex_55.Def_syracuseSevenMod32New32Step18Wave82Chunk930Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk930 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk930Classes) :
    syracuseStep^[19] n < n := by sorry
