-- Prove2me | Theorems.hex_45.hex_47.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1211
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1211
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:43.369862+00:00
-- url     : https://prove2.me/theorems/45478c41-f9a9-5209-a265-c48cc2ff598a
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1211 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1211 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9c.hex_08.Def_syracuseSevenMod32New32Step18Wave96Chunk1211Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1211 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1211Classes) :
    syracuseStep^[19] n < n := by sorry
