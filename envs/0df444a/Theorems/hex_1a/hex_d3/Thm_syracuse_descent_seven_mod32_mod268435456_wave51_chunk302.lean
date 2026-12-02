-- Prove2me | Theorems.hex_1a.hex_d3.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk302
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk302
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:03.883153+00:00
-- url     : https://prove2.me/theorems/1ad3df55-00a1-5ecb-bc0f-2d44ee4a2673
-- title:
--   Syracuse 15-step descent, wave 51 chunk 302 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 302 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_23.Def_syracuseSevenMod32New32Step18Wave51Chunk302Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk302 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk302Classes) :
    syracuseStep^[19] n < n := by sorry
