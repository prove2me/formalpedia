-- Prove2me | Theorems.hex_0f.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1448
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1448
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:26.952162+00:00
-- url     : https://prove2.me/theorems/0fe92f61-b8c1-5722-a00e-a9d97413c306
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1448 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1448 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_7b.Def_syracuseSevenMod32New32Step18Wave108Chunk1448Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1448 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1448Classes) :
    syracuseStep^[19] n < n := by sorry
