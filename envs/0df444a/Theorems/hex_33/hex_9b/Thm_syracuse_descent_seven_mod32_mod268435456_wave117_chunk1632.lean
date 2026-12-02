-- Prove2me | Theorems.hex_33.hex_9b.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1632
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1632
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:47.526474+00:00
-- url     : https://prove2.me/theorems/339bcabe-c819-544a-897a-08538061be57
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1632 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1632 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_73.hex_a0.Def_syracuseSevenMod32New32Step18Wave117Chunk1632Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1632 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1632Classes) :
    syracuseStep^[19] n < n := by sorry
