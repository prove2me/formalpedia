-- Prove2me | Theorems.hex_21.hex_5e.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk781
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk781
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:36.480514+00:00
-- url     : https://prove2.me/theorems/215e25eb-e227-54c2-bd4e-1442064eab72
-- title:
--   Syracuse 15-step descent, wave 75 chunk 781 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 781 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9e.hex_3f.Def_syracuseSevenMod32New32Step18Wave75Chunk781Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk781 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk781Classes) :
    syracuseStep^[19] n < n := by sorry
