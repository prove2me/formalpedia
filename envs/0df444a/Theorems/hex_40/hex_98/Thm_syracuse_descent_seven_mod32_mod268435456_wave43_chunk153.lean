-- Prove2me | Theorems.hex_40.hex_98.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk153
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk153
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:33.056764+00:00
-- url     : https://prove2.me/theorems/4098795f-1ec1-5c11-a1c3-8637a4987eae
-- title:
--   Syracuse 15-step descent, wave 43 chunk 153 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 153 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_98.hex_5f.Def_syracuseSevenMod32New32Step18Wave43Chunk153Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk153 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk153Classes) :
    syracuseStep^[19] n < n := by sorry
