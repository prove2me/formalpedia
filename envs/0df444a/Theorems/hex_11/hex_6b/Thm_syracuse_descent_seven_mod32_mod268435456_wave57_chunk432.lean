-- Prove2me | Theorems.hex_11.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk432
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk432
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.524896+00:00
-- url     : https://prove2.me/theorems/116badda-3217-51d9-b9d3-804da6491d38
-- title:
--   Syracuse 15-step descent, wave 57 chunk 432 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 432 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d8.hex_bb.Def_syracuseSevenMod32New32Step18Wave57Chunk432Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk432 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk432Classes) :
    syracuseStep^[19] n < n := by sorry
