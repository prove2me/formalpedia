-- Prove2me | Theorems.hex_0a.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1400
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1400
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:16.578571+00:00
-- url     : https://prove2.me/theorems/0ad640a2-d63b-595a-aabc-7b556fc6d8dd
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1400 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1400 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f9.hex_78.Def_syracuseSevenMod32New32Step18Wave105Chunk1400Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1400 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1400Classes) :
    syracuseStep^[19] n < n := by sorry
