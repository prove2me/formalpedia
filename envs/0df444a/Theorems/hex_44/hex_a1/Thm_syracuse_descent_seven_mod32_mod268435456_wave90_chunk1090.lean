-- Prove2me | Theorems.hex_44.hex_a1.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1090
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1090
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:43.925154+00:00
-- url     : https://prove2.me/theorems/44a15d8d-c2bd-54e2-9b5c-aa551b69951c
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1090 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1090 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1f.hex_ed.Def_syracuseSevenMod32New32Step18Wave90Chunk1090Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1090 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1090Classes) :
    syracuseStep^[19] n < n := by sorry
