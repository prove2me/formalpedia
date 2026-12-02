-- Prove2me | Theorems.hex_0d.hex_aa.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk68
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk68
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:50.698179+00:00
-- url     : https://prove2.me/theorems/0daacb2c-72dd-54ae-b560-5272ac8ccef8
-- title:
--   Syracuse 15-step descent, wave 39 chunk 68 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 68 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c2.hex_a1.Def_syracuseSevenMod32New32Step18Wave39Chunk68Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk68 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk68Classes) :
    syracuseStep^[19] n < n := by sorry
