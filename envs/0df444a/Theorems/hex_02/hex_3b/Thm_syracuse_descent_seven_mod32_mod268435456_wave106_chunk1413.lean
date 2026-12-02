-- Prove2me | Theorems.hex_02.hex_3b.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1413
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1413
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:56.004712+00:00
-- url     : https://prove2.me/theorems/023b906f-af73-56f5-b926-9d66ea4fd2ee
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1413 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1413 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_01.Def_syracuseSevenMod32New32Step18Wave106Chunk1413Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1413 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1413Classes) :
    syracuseStep^[19] n < n := by sorry
