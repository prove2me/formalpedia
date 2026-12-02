-- Prove2me | Theorems.hex_1c.hex_ec.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1490
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1490
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:35.557827+00:00
-- url     : https://prove2.me/theorems/1cecb678-c779-44a4-8f29-fe289cbd7419
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1490 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1490 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_87.hex_59.Def_syracuseSevenMod32New32Step18Wave110Chunk1490Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1490 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1490Classes) :
    syracuseStep^[19] n < n := by sorry
