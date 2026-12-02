-- Prove2me | Theorems.hex_37.hex_3c.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1624
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1624
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:46.224308+00:00
-- url     : https://prove2.me/theorems/373c90ee-49c1-5db9-8a6c-a494c49ba850
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1624 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1624 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c6.hex_f8.Def_syracuseSevenMod32New32Step18Wave117Chunk1624Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1624 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1624Classes) :
    syracuseStep^[19] n < n := by sorry
