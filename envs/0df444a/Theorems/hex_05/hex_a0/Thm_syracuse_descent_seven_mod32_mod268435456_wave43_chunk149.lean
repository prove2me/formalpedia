-- Prove2me | Theorems.hex_05.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk149
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk149
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:32.80682+00:00
-- url     : https://prove2.me/theorems/05a0ffc7-ebba-5774-9bc4-63e328d10b95
-- title:
--   Syracuse 15-step descent, wave 43 chunk 149 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 149 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_3d.Def_syracuseSevenMod32New32Step18Wave43Chunk149Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk149 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk149Classes) :
    syracuseStep^[19] n < n := by sorry
