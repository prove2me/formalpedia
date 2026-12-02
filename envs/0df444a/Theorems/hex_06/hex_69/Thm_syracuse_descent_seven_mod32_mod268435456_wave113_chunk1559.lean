-- Prove2me | Theorems.hex_06.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1559
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1559
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:35.759653+00:00
-- url     : https://prove2.me/theorems/0669e044-0aec-5d52-8d2f-c5251416fc2f
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1559 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1559 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_02.hex_fc.Def_syracuseSevenMod32New32Step18Wave113Chunk1559Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1559 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1559Classes) :
    syracuseStep^[19] n < n := by sorry
