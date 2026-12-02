-- Prove2me | Theorems.hex_25.hex_a7.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk544
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk544
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:07.432557+00:00
-- url     : https://prove2.me/theorems/25a706dc-a005-53f4-a8f3-854cadb7e807
-- title:
--   Syracuse 15-step descent, wave 63 chunk 544 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 544 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_3e.Def_syracuseSevenMod32New32Step18Wave63Chunk544Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk544 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk544Classes) :
    syracuseStep^[19] n < n := by sorry
