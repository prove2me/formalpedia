-- Prove2me | Theorems.hex_1b.hex_9a.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk411
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk411
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:40.109969+00:00
-- url     : https://prove2.me/theorems/1b9a0af4-5706-5822-8806-4b56f2e9c365
-- title:
--   Syracuse 15-step descent, wave 56 chunk 411 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 411 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_85.hex_7a.Def_syracuseSevenMod32New32Step18Wave56Chunk411Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk411 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk411Classes) :
    syracuseStep^[19] n < n := by sorry
