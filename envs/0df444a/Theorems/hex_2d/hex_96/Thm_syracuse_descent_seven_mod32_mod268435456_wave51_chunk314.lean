-- Prove2me | Theorems.hex_2d.hex_96.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk314
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk314
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:06.199152+00:00
-- url     : https://prove2.me/theorems/2d96d6cd-e404-540e-bd60-b4adba0226e6
-- title:
--   Syracuse 15-step descent, wave 51 chunk 314 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 314 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fe.hex_42.Def_syracuseSevenMod32New32Step18Wave51Chunk314Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk314 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk314Classes) :
    syracuseStep^[19] n < n := by sorry
