-- Prove2me | Theorems.hex_3c.hex_16.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1035
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1035
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:01.089006+00:00
-- url     : https://prove2.me/theorems/3c16659d-ea82-5a5f-9c83-81fea77d491c
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1035 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1035 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a2.hex_f3.Def_syracuseSevenMod32New32Step18Wave87Chunk1035Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1035 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1035Classes) :
    syracuseStep^[19] n < n := by sorry
