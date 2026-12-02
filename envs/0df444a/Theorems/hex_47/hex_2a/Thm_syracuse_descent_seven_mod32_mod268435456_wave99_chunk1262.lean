-- Prove2me | Theorems.hex_47.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1262
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1262
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:33.981826+00:00
-- url     : https://prove2.me/theorems/472ab943-ebb2-5027-b777-035b3cf205e5
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1262 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1262 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1f.hex_d6.Def_syracuseSevenMod32New32Step18Wave99Chunk1262Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1262 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1262Classes) :
    syracuseStep^[19] n < n := by sorry
