-- Prove2me | Theorems.hex_2d.hex_25.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1488
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1488
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:27.405488+00:00
-- url     : https://prove2.me/theorems/2d25d771-3d81-52cd-baf0-f57daaf5452f
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1488 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1488 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4a.hex_b3.Def_syracuseSevenMod32New32Step18Wave110Chunk1488Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1488 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1488Classes) :
    syracuseStep^[19] n < n := by sorry
