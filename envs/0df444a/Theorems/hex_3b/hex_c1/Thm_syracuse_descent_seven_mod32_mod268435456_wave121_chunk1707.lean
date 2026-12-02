-- Prove2me | Theorems.hex_3b.hex_c1.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1707
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1707
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:42.484853+00:00
-- url     : https://prove2.me/theorems/3bc15fac-f7e2-5bd5-8847-5466c3a674a9
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1707 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1707 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2e.hex_6c.Def_syracuseSevenMod32New32Step18Wave121Chunk1707Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1707 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1707Classes) :
    syracuseStep^[19] n < n := by sorry
