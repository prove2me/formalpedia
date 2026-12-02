-- Prove2me | Theorems.hex_39.hex_e8.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk518
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk518
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:03.459556+00:00
-- url     : https://prove2.me/theorems/39e83638-fa17-5e8e-9678-2c37bbfd2fed
-- title:
--   Syracuse 15-step descent, wave 61 chunk 518 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 518 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d7.hex_df.Def_syracuseSevenMod32New32Step18Wave61Chunk518Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk518 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk518Classes) :
    syracuseStep^[19] n < n := by sorry
