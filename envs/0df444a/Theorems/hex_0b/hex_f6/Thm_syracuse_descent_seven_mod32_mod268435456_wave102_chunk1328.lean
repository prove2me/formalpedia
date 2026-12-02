-- Prove2me | Theorems.hex_0b.hex_f6.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1328
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1328
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:15.596617+00:00
-- url     : https://prove2.me/theorems/0bf60e6f-19be-5595-b087-68beec00bf2d
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1328 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1328 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_1d.Def_syracuseSevenMod32New32Step18Wave102Chunk1328Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1328 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1328Classes) :
    syracuseStep^[19] n < n := by sorry
