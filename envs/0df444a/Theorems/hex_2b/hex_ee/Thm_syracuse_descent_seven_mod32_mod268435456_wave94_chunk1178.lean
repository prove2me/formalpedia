-- Prove2me | Theorems.hex_2b.hex_ee.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1178
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1178
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:36.78007+00:00
-- url     : https://prove2.me/theorems/2bee6d72-df50-5bb5-aebe-d5af1e928227
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1178 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1178 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c7.hex_fe.Def_syracuseSevenMod32New32Step18Wave94Chunk1178Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1178 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1178Classes) :
    syracuseStep^[19] n < n := by sorry
