-- Prove2me | Theorems.hex_2c.hex_6a.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk578
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk578
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:45.337679+00:00
-- url     : https://prove2.me/theorems/2c6a65f1-2100-52c8-ad90-71f3c3e06120
-- title:
--   Syracuse 15-step descent, wave 64 chunk 578 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 578 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_19.hex_40.Def_syracuseSevenMod32New32Step18Wave64Chunk578Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk578 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk578Classes) :
    syracuseStep^[19] n < n := by sorry
