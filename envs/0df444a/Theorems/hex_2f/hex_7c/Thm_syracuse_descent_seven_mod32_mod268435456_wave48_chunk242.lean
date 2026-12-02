-- Prove2me | Theorems.hex_2f.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk242
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk242
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:05.491201+00:00
-- url     : https://prove2.me/theorems/2f7c40f5-9201-4f7c-a22b-e473df885781
-- title:
--   Syracuse 15-step descent, wave 48 chunk 242 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 242 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3b.hex_a5.Def_syracuseSevenMod32New32Step18Wave48Chunk242Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk242 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk242Classes) :
    syracuseStep^[19] n < n := by sorry
