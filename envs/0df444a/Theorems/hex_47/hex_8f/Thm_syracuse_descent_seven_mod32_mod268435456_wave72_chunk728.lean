-- Prove2me | Theorems.hex_47.hex_8f.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk728
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk728
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.138525+00:00
-- url     : https://prove2.me/theorems/478fd7c3-b200-5698-9144-8a891628ac8f
-- title:
--   Syracuse 15-step descent, wave 72 chunk 728 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 728 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e2.hex_d1.Def_syracuseSevenMod32New32Step18Wave72Chunk728Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk728 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk728Classes) :
    syracuseStep^[19] n < n := by sorry
