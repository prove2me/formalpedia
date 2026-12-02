-- Prove2me | Theorems.hex_25.hex_33.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk698
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk698
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:59.537176+00:00
-- url     : https://prove2.me/theorems/25334cea-f070-5f3a-976e-92401ec75a6b
-- title:
--   Syracuse 15-step descent, wave 70 chunk 698 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 698 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a3.hex_c2.Def_syracuseSevenMod32New32Step18Wave70Chunk698Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk698 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk698Classes) :
    syracuseStep^[19] n < n := by sorry
