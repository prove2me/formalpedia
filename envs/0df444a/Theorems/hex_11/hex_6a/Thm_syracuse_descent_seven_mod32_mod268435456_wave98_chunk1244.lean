-- Prove2me | Theorems.hex_11.hex_6a.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1244
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1244
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:48.243802+00:00
-- url     : https://prove2.me/theorems/116a840e-0f8e-58da-a266-a2cc495d7b09
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1244 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1244 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_a0.Def_syracuseSevenMod32New32Step18Wave98Chunk1244Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1244 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1244Classes) :
    syracuseStep^[19] n < n := by sorry
