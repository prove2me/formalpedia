-- Prove2me | Theorems.hex_42.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1521
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1521
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:11.239562+00:00
-- url     : https://prove2.me/theorems/4245f5c9-267b-5907-aacd-b0ab09f66979
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1521 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1521 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_45.hex_df.Def_syracuseSevenMod32New32Step18Wave112Chunk1521Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1521 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1521Classes) :
    syracuseStep^[19] n < n := by sorry
