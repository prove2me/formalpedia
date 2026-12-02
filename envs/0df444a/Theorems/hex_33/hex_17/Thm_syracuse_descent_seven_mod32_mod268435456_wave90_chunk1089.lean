-- Prove2me | Theorems.hex_33.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1089
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1089
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:45.739165+00:00
-- url     : https://prove2.me/theorems/3317d1f8-b65f-47ff-b956-8e17ff2dd38c
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1089 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1089 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2b.hex_45.Def_syracuseSevenMod32New32Step18Wave90Chunk1089Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1089 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1089Classes) :
    syracuseStep^[19] n < n := by sorry
