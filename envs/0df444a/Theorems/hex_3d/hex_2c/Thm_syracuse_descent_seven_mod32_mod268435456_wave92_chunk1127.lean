-- Prove2me | Theorems.hex_3d.hex_2c.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1127
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1127
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:28.743154+00:00
-- url     : https://prove2.me/theorems/3d2cd33e-8806-53a5-b9cb-3a98f99e5d20
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1127 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1127 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_98.hex_82.Def_syracuseSevenMod32New32Step18Wave92Chunk1127Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1127 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1127Classes) :
    syracuseStep^[19] n < n := by sorry
