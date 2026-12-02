-- Prove2me | Theorems.hex_20.hex_1d.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk517
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk517
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:03.085898+00:00
-- url     : https://prove2.me/theorems/201d8ccb-0c6b-5eb7-8366-6fe08e16ff80
-- title:
--   Syracuse 15-step descent, wave 61 chunk 517 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 517 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e4.hex_f0.Def_syracuseSevenMod32New32Step18Wave61Chunk517Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk517 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk517Classes) :
    syracuseStep^[19] n < n := by sorry
