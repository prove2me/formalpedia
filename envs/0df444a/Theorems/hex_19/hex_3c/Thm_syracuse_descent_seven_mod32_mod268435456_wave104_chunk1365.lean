-- Prove2me | Theorems.hex_19.hex_3c.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1365
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1365
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:04.048777+00:00
-- url     : https://prove2.me/theorems/193c9019-c37b-54d1-b926-1bb8ebb64516
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1365 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1365 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_35.Def_syracuseSevenMod32New32Step18Wave104Chunk1365Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1365 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1365Classes) :
    syracuseStep^[19] n < n := by sorry
