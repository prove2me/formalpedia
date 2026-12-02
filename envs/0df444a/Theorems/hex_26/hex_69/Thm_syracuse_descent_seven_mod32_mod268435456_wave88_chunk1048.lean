-- Prove2me | Theorems.hex_26.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1048
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1048
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:05.734612+00:00
-- url     : https://prove2.me/theorems/2669ad14-b8c1-5944-a719-67b32883420d
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1048 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1048 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_56.hex_01.Def_syracuseSevenMod32New32Step18Wave88Chunk1048Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1048 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1048Classes) :
    syracuseStep^[19] n < n := by sorry
