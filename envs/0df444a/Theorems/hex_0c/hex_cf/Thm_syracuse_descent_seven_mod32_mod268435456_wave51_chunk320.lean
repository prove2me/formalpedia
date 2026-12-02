-- Prove2me | Theorems.hex_0c.hex_cf.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk320
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk320
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:06.54016+00:00
-- url     : https://prove2.me/theorems/0ccf3d30-9f96-546d-b221-9d1cd12fea8e
-- title:
--   Syracuse 15-step descent, wave 51 chunk 320 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 320 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_48.Def_syracuseSevenMod32New32Step18Wave51Chunk320Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk320 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk320Classes) :
    syracuseStep^[19] n < n := by sorry
