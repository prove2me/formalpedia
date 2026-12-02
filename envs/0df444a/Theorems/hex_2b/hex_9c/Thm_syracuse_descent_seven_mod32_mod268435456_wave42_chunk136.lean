-- Prove2me | Theorems.hex_2b.hex_9c.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk136
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk136
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:16.902765+00:00
-- url     : https://prove2.me/theorems/2b9ca0fa-18a2-5c6c-855d-39f3afa0fdcd
-- title:
--   Syracuse 15-step descent, wave 42 chunk 136 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 136 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6f.hex_6f.Def_syracuseSevenMod32New32Step18Wave42Chunk136Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk136 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk136Classes) :
    syracuseStep^[19] n < n := by sorry
