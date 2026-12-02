-- Prove2me | Theorems.hex_25.hex_8a.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk53
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk53
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:25.365772+00:00
-- url     : https://prove2.me/theorems/258a1ff1-bf9d-5ce0-ab04-484fc55da426
-- title:
--   Syracuse 15-step descent, wave 38 chunk 53 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 53 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_b2.Def_syracuseSevenMod32New32Step18Wave38Chunk53Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk53 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk53Classes) :
    syracuseStep^[19] n < n := by sorry
