-- Prove2me | Theorems.hex_16.hex_44.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1167
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1167
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:35.972159+00:00
-- url     : https://prove2.me/theorems/1644489c-2e30-58eb-ac34-999a2b928dbd
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1167 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1167 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1d.hex_19.Def_syracuseSevenMod32New32Step18Wave94Chunk1167Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1167 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1167Classes) :
    syracuseStep^[19] n < n := by sorry
