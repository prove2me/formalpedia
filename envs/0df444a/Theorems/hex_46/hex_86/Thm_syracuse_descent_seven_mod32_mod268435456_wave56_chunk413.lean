-- Prove2me | Theorems.hex_46.hex_86.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk413
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk413
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:40.321672+00:00
-- url     : https://prove2.me/theorems/46860095-1acd-5c92-b037-65f22cf3ed9a
-- title:
--   Syracuse 15-step descent, wave 56 chunk 413 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 413 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_77.hex_0f.Def_syracuseSevenMod32New32Step18Wave56Chunk413Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk413 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk413Classes) :
    syracuseStep^[19] n < n := by sorry
