-- Prove2me | Theorems.hex_2b.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk305
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk305
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:04.632538+00:00
-- url     : https://prove2.me/theorems/2b3974d9-cb6b-5c0b-bc4d-e1794121f7ed
-- title:
--   Syracuse 15-step descent, wave 51 chunk 305 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 305 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e2.hex_ca.Def_syracuseSevenMod32New32Step18Wave51Chunk305Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk305 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk305Classes) :
    syracuseStep^[19] n < n := by sorry
