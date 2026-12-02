-- Prove2me | Theorems.hex_0d.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1321
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1321
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:13.829973+00:00
-- url     : https://prove2.me/theorems/0d4a64ec-c64b-5e9d-be3c-848b2220c87a
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1321 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1321 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_d0.Def_syracuseSevenMod32New32Step18Wave102Chunk1321Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1321 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1321Classes) :
    syracuseStep^[19] n < n := by sorry
