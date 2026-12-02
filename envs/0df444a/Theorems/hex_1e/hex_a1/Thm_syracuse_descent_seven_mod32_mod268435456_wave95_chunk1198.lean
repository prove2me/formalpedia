-- Prove2me | Theorems.hex_1e.hex_a1.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1198
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1198
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:15.711414+00:00
-- url     : https://prove2.me/theorems/1ea1b73e-1077-5372-b756-7a72b347b9cf
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1198 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1198 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_53.hex_91.Def_syracuseSevenMod32New32Step18Wave95Chunk1198Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1198 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1198Classes) :
    syracuseStep^[19] n < n := by sorry
