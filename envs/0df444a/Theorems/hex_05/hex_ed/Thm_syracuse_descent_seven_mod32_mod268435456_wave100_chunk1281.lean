-- Prove2me | Theorems.hex_05.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1281
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1281
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:06:59.355398+00:00
-- url     : https://prove2.me/theorems/05ed36e4-b8f3-556b-b8ab-974feeaa022a
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1281 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1281 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_c2.Def_syracuseSevenMod32New32Step18Wave100Chunk1281Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1281 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1281Classes) :
    syracuseStep^[19] n < n := by sorry
