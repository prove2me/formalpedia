-- Prove2me | Theorems.hex_0b.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk182
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk182
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:32.197416+00:00
-- url     : https://prove2.me/theorems/0b7c9f14-2409-59e8-9dd4-4fc9c451506e
-- title:
--   Syracuse 15-step descent, wave 45 chunk 182 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 182 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_69.Def_syracuseSevenMod32New32Step18Wave45Chunk182Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk182 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk182Classes) :
    syracuseStep^[19] n < n := by sorry
