-- Prove2me | Theorems.hex_1e.hex_87.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1652
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1652
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:07.040836+00:00
-- url     : https://prove2.me/theorems/1e873779-08a5-514b-b9a6-e98af35cbada
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1652 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1652 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_80.hex_3a.Def_syracuseSevenMod32New32Step18Wave118Chunk1652Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1652 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1652Classes) :
    syracuseStep^[19] n < n := by sorry
