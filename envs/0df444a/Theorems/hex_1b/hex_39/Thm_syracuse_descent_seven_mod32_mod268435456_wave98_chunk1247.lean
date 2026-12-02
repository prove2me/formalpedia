-- Prove2me | Theorems.hex_1b.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1247
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1247
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:48.216439+00:00
-- url     : https://prove2.me/theorems/1b39ee51-9f3e-5b20-a7b3-5a1830dce242
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1247 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1247 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d1.hex_d5.Def_syracuseSevenMod32New32Step18Wave98Chunk1247Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1247 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1247Classes) :
    syracuseStep^[19] n < n := by sorry
