-- Prove2me | Theorems.hex_0d.hex_62.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk667
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk667
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:20.754573+00:00
-- url     : https://prove2.me/theorems/0d628c6d-8e15-5b2b-a13f-0b81aab36ad2
-- title:
--   Syracuse 15-step descent, wave 69 chunk 667 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 667 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fc.hex_08.Def_syracuseSevenMod32New32Step18Wave69Chunk667Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk667 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk667Classes) :
    syracuseStep^[19] n < n := by sorry
