-- Prove2me | Theorems.hex_3b.hex_59.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk481
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk481
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:21.380192+00:00
-- url     : https://prove2.me/theorems/3b59e4ef-d448-5238-a817-bd6ce30a1a48
-- title:
--   Syracuse 15-step descent, wave 60 chunk 481 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 481 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_07.hex_00.Def_syracuseSevenMod32New32Step18Wave60Chunk481Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk481 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk481Classes) :
    syracuseStep^[19] n < n := by sorry
