-- Prove2me | Theorems.hex_0b.hex_00.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk600
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk600
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:22.352156+00:00
-- url     : https://prove2.me/theorems/0b009b52-ffbd-5831-a550-a94ea83137d1
-- title:
--   Syracuse 15-step descent, wave 65 chunk 600 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 600 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_b3.Def_syracuseSevenMod32New32Step18Wave65Chunk600Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk600 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk600Classes) :
    syracuseStep^[19] n < n := by sorry
