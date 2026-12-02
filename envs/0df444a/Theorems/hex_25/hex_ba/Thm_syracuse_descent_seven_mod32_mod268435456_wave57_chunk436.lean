-- Prove2me | Theorems.hex_25.hex_ba.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk436
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk436
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.193658+00:00
-- url     : https://prove2.me/theorems/25ba2c79-0d1b-560c-9752-d70344cb4a58
-- title:
--   Syracuse 15-step descent, wave 57 chunk 436 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 436 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_38.hex_a2.Def_syracuseSevenMod32New32Step18Wave57Chunk436Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk436 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk436Classes) :
    syracuseStep^[19] n < n := by sorry
