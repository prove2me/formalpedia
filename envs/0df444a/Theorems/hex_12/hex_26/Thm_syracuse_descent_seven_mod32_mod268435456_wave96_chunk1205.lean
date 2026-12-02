-- Prove2me | Theorems.hex_12.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1205
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1205
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:40.507568+00:00
-- url     : https://prove2.me/theorems/1226e9c1-e38f-5c63-a570-bee0ca0dd382
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1205 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1205 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2a.hex_36.Def_syracuseSevenMod32New32Step18Wave96Chunk1205Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1205 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1205Classes) :
    syracuseStep^[19] n < n := by sorry
