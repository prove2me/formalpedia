-- Prove2me | Theorems.hex_1b.hex_23.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk737
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk737
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.904161+00:00
-- url     : https://prove2.me/theorems/1b23699a-988f-543f-9288-f007e2d20cf1
-- title:
--   Syracuse 15-step descent, wave 72 chunk 737 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 737 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_38.hex_5c.Def_syracuseSevenMod32New32Step18Wave72Chunk737Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk737 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk737Classes) :
    syracuseStep^[19] n < n := by sorry
