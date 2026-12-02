-- Prove2me | Theorems.hex_2a.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk642
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk642
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:47.523448+00:00
-- url     : https://prove2.me/theorems/2ad9a51a-7097-5884-8795-289cd5051985
-- title:
--   Syracuse 15-step descent, wave 68 chunk 642 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 642 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_53.hex_06.Def_syracuseSevenMod32New32Step18Wave68Chunk642Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk642 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk642Classes) :
    syracuseStep^[19] n < n := by sorry
