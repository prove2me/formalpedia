-- Prove2me | Theorems.hex_0f.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk566
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk566
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:43.942574+00:00
-- url     : https://prove2.me/theorems/0f88655a-005d-525e-9721-0e672fb1bd90
-- title:
--   Syracuse 15-step descent, wave 64 chunk 566 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 566 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_0c.Def_syracuseSevenMod32New32Step18Wave64Chunk566Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk566 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk566Classes) :
    syracuseStep^[19] n < n := by sorry
