-- Prove2me | Theorems.hex_32.hex_6a.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1441
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1441
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:25.752482+00:00
-- url     : https://prove2.me/theorems/326a694e-6c09-5f87-b29a-077f65d62200
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1441 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1441 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9a.hex_34.Def_syracuseSevenMod32New32Step18Wave108Chunk1441Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1441 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1441Classes) :
    syracuseStep^[19] n < n := by sorry
