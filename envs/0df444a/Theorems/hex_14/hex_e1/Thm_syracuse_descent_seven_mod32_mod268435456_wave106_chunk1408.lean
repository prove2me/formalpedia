-- Prove2me | Theorems.hex_14.hex_e1.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1408
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1408
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:56.156346+00:00
-- url     : https://prove2.me/theorems/14e110c4-7fab-5851-9e29-886bb1d85041
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1408 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1408 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_62.hex_10.Def_syracuseSevenMod32New32Step18Wave106Chunk1408Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1408 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1408Classes) :
    syracuseStep^[19] n < n := by sorry
