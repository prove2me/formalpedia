-- Prove2me | Theorems.hex_08.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1133
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1133
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:30.076955+00:00
-- url     : https://prove2.me/theorems/084528b8-1975-534b-a464-f341f2f25c63
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1133 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1133 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e2.hex_d9.Def_syracuseSevenMod32New32Step18Wave92Chunk1133Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1133 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1133Classes) :
    syracuseStep^[19] n < n := by sorry
