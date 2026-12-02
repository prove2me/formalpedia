-- Prove2me | Theorems.hex_35.hex_5e.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk713
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk713
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:32.055389+00:00
-- url     : https://prove2.me/theorems/355e0e6e-6667-50c4-8507-d7858a0a550c
-- title:
--   Syracuse 15-step descent, wave 71 chunk 713 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 713 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_6c.Def_syracuseSevenMod32New32Step18Wave71Chunk713Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk713 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk713Classes) :
    syracuseStep^[19] n < n := by sorry
