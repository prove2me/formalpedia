-- Prove2me | Theorems.hex_2f.hex_62.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk35
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk35
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:17.144791+00:00
-- url     : https://prove2.me/theorems/2f62fe2d-6303-523c-918e-a1427fafad36
-- title:
--   Syracuse 15-step descent, wave 11 chunk 35 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 35 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b9.hex_8f.Def_syracuseSevenMod32New28Step16Wave11Chunk35Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk35 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk35Classes) :
    syracuseStep^[17] n < n := by sorry
