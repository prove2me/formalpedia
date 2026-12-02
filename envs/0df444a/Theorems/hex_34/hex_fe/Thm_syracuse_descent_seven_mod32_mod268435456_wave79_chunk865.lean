-- Prove2me | Theorems.hex_34.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk865
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk865
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:23.150306+00:00
-- url     : https://prove2.me/theorems/34fe26db-72f3-5410-b42c-913ef5388d27
-- title:
--   Syracuse 15-step descent, wave 79 chunk 865 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 865 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_d2.Def_syracuseSevenMod32New32Step18Wave79Chunk865Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk865 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk865Classes) :
    syracuseStep^[19] n < n := by sorry
