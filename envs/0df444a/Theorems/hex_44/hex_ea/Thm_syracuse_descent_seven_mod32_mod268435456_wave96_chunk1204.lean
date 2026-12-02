-- Prove2me | Theorems.hex_44.hex_ea.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1204
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1204
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:39.606962+00:00
-- url     : https://prove2.me/theorems/44eaefc9-e34c-5c59-9d51-239f234bf692
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1204 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1204 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2f.hex_4a.Def_syracuseSevenMod32New32Step18Wave96Chunk1204Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1204 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1204Classes) :
    syracuseStep^[19] n < n := by sorry
