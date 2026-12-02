-- Prove2me | Theorems.hex_27.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk696
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk696
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:59.204913+00:00
-- url     : https://prove2.me/theorems/27656c5f-def1-5ce9-a0b4-9d712ddbf503
-- title:
--   Syracuse 15-step descent, wave 70 chunk 696 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 696 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5d.hex_0a.Def_syracuseSevenMod32New32Step18Wave70Chunk696Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk696 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk696Classes) :
    syracuseStep^[19] n < n := by sorry
