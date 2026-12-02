-- Prove2me | Theorems.hex_1f.hex_cc.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1264
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1264
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:34.323044+00:00
-- url     : https://prove2.me/theorems/1fcc9321-898a-5a2e-9e61-cab02f286466
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1264 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1264 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d7.hex_8d.Def_syracuseSevenMod32New32Step18Wave99Chunk1264Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1264 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1264Classes) :
    syracuseStep^[19] n < n := by sorry
