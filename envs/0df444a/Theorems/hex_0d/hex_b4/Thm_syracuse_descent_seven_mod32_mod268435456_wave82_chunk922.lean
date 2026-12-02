-- Prove2me | Theorems.hex_0d.hex_b4.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk922
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk922
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:23.831219+00:00
-- url     : https://prove2.me/theorems/0db48956-9c3c-5cb9-8c4e-072b1f8a5a0b
-- title:
--   Syracuse 15-step descent, wave 82 chunk 922 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 922 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c6.hex_41.Def_syracuseSevenMod32New32Step18Wave82Chunk922Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk922 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk922Classes) :
    syracuseStep^[19] n < n := by sorry
