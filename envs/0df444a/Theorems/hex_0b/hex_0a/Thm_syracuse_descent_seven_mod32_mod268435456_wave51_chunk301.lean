-- Prove2me | Theorems.hex_0b.hex_0a.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk301
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk301
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:04.508947+00:00
-- url     : https://prove2.me/theorems/0b0a2905-c602-50bf-87d9-0a4fa1fc88cd
-- title:
--   Syracuse 15-step descent, wave 51 chunk 301 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 301 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9e.hex_c2.Def_syracuseSevenMod32New32Step18Wave51Chunk301Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk301 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk301Classes) :
    syracuseStep^[19] n < n := by sorry
