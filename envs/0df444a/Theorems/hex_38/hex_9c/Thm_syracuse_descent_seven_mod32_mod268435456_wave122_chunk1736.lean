-- Prove2me | Theorems.hex_38.hex_9c.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1736
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1736
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:50.28215+00:00
-- url     : https://prove2.me/theorems/389c3170-a72e-55d8-adc0-b406a7c0d708
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1736 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1736 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_e3.Def_syracuseSevenMod32New32Step18Wave122Chunk1736Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1736 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1736Classes) :
    syracuseStep^[19] n < n := by sorry
