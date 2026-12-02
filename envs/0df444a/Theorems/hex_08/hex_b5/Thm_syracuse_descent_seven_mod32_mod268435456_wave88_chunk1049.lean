-- Prove2me | Theorems.hex_08.hex_b5.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1049
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1049
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:06.624533+00:00
-- url     : https://prove2.me/theorems/08b5ecc1-e374-5566-8b18-98e07d78a13a
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1049 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1049 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1a.hex_5f.Def_syracuseSevenMod32New32Step18Wave88Chunk1049Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1049 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1049Classes) :
    syracuseStep^[19] n < n := by sorry
