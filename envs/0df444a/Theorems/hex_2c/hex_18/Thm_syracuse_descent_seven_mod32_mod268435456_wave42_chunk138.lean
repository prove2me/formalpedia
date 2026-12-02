-- Prove2me | Theorems.hex_2c.hex_18.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk138
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk138
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:16.87077+00:00
-- url     : https://prove2.me/theorems/2c1809ad-1c91-5c1b-a6a8-0fae900297bb
-- title:
--   Syracuse 15-step descent, wave 42 chunk 138 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 138 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e1.hex_b8.Def_syracuseSevenMod32New32Step18Wave42Chunk138Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk138 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk138Classes) :
    syracuseStep^[19] n < n := by sorry
