-- Prove2me | Theorems.hex_0c.hex_ae.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1542
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1542
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:34.643584+00:00
-- url     : https://prove2.me/theorems/0caed9ab-be9b-558e-8e3d-4e0eed9d4bcf
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1542 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1542 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a7.hex_a6.Def_syracuseSevenMod32New32Step18Wave113Chunk1542Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1542 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1542Classes) :
    syracuseStep^[19] n < n := by sorry
