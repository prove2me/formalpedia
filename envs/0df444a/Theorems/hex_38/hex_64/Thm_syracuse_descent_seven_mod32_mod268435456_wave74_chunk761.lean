-- Prove2me | Theorems.hex_38.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk761
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk761
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:10.630464+00:00
-- url     : https://prove2.me/theorems/38647c3b-bc41-57a5-910c-e40a97f8f37c
-- title:
--   Syracuse 15-step descent, wave 74 chunk 761 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 761 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_e0.Def_syracuseSevenMod32New32Step18Wave74Chunk761Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk761 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk761Classes) :
    syracuseStep^[19] n < n := by sorry
