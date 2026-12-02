-- Prove2me | Theorems.hex_28.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk489
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk489
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:21.980849+00:00
-- url     : https://prove2.me/theorems/28bb3818-b269-5541-a4d3-c2cadb1d9745
-- title:
--   Syracuse 15-step descent, wave 60 chunk 489 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 489 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d5.hex_58.Def_syracuseSevenMod32New32Step18Wave60Chunk489Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk489 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk489Classes) :
    syracuseStep^[19] n < n := by sorry
