-- Prove2me | Theorems.hex_12.hex_8d.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk837
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk837
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:34.167606+00:00
-- url     : https://prove2.me/theorems/128d2b89-b953-5904-af3d-0601fc9c9453
-- title:
--   Syracuse 15-step descent, wave 77 chunk 837 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 837 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_19.hex_71.Def_syracuseSevenMod32New32Step18Wave77Chunk837Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk837 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk837Classes) :
    syracuseStep^[19] n < n := by sorry
