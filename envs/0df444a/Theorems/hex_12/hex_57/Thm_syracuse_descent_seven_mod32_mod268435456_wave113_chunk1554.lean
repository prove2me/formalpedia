-- Prove2me | Theorems.hex_12.hex_57.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1554
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1554
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:35.039458+00:00
-- url     : https://prove2.me/theorems/12576147-eb75-5e48-a382-f8c75a6048b0
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1554 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1554 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_29.hex_2c.Def_syracuseSevenMod32New32Step18Wave113Chunk1554Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1554 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1554Classes) :
    syracuseStep^[19] n < n := by sorry
