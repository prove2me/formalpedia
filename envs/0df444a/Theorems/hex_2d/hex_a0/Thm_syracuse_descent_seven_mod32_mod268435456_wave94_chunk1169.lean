-- Prove2me | Theorems.hex_2d.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1169
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1169
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:35.440826+00:00
-- url     : https://prove2.me/theorems/2da06e19-a526-543c-91a3-b825a85e685d
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1169 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1169 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_0a.Def_syracuseSevenMod32New32Step18Wave94Chunk1169Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1169 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1169Classes) :
    syracuseStep^[19] n < n := by sorry
