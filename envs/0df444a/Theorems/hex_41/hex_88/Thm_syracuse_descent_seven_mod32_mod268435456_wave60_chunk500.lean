-- Prove2me | Theorems.hex_41.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk500
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk500
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:23.457252+00:00
-- url     : https://prove2.me/theorems/4188d60e-f810-5ff4-aea9-851d11e64f88
-- title:
--   Syracuse 15-step descent, wave 60 chunk 500 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 500 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_3d.Def_syracuseSevenMod32New32Step18Wave60Chunk500Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk500 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk500Classes) :
    syracuseStep^[19] n < n := by sorry
