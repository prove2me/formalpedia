-- Prove2me | Theorems.hex_26.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1098
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1098
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:45.063565+00:00
-- url     : https://prove2.me/theorems/2617a2fc-9e54-52ff-8618-d672b8fd2629
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1098 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1098 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_90.hex_9c.Def_syracuseSevenMod32New32Step18Wave90Chunk1098Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1098 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1098Classes) :
    syracuseStep^[19] n < n := by sorry
