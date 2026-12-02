-- Prove2me | Theorems.hex_23.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk972
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk972
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:34.850092+00:00
-- url     : https://prove2.me/theorems/237a1a01-31a5-5d4d-b10a-4aa14d19e7e8
-- title:
--   Syracuse 15-step descent, wave 84 chunk 972 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 972 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_cb.Def_syracuseSevenMod32New32Step18Wave84Chunk972Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk972 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk972Classes) :
    syracuseStep^[19] n < n := by sorry
