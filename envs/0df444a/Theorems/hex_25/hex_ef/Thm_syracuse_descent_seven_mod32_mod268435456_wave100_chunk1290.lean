-- Prove2me | Theorems.hex_25.hex_ef.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1290
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1290
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:00.290876+00:00
-- url     : https://prove2.me/theorems/25ef890e-db96-5d09-af91-88acaf5f2300
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1290 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1290 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0f.hex_6f.Def_syracuseSevenMod32New32Step18Wave100Chunk1290Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1290 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1290Classes) :
    syracuseStep^[19] n < n := by sorry
