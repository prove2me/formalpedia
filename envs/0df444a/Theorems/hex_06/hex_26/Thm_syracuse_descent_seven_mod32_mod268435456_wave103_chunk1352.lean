-- Prove2me | Theorems.hex_06.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1352
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1352
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:50.239224+00:00
-- url     : https://prove2.me/theorems/0626b1d1-bef6-5608-9e17-74362cc31512
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1352 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1352 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a7.hex_b2.Def_syracuseSevenMod32New32Step18Wave103Chunk1352Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1352 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1352Classes) :
    syracuseStep^[19] n < n := by sorry
