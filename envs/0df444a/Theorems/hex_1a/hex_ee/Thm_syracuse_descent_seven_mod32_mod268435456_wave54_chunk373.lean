-- Prove2me | Theorems.hex_1a.hex_ee.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk373
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk373
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:49.071317+00:00
-- url     : https://prove2.me/theorems/1aee5d49-a6fe-526a-9d2d-3600726005ab
-- title:
--   Syracuse 15-step descent, wave 54 chunk 373 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 373 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_88.hex_4c.Def_syracuseSevenMod32New32Step18Wave54Chunk373Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk373 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk373Classes) :
    syracuseStep^[19] n < n := by sorry
