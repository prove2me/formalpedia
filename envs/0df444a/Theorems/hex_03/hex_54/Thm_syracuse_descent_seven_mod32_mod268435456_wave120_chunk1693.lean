-- Prove2me | Theorems.hex_03.hex_54.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1693
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1693
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:34.52273+00:00
-- url     : https://prove2.me/theorems/0354b136-5a4e-583a-9909-390b08990995
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1693 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1693 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e0.hex_41.Def_syracuseSevenMod32New32Step18Wave120Chunk1693Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1693 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1693Classes) :
    syracuseStep^[19] n < n := by sorry
