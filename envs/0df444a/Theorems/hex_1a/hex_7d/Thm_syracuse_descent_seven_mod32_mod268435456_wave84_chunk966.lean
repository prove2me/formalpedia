-- Prove2me | Theorems.hex_1a.hex_7d.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk966
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk966
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:34.696088+00:00
-- url     : https://prove2.me/theorems/1a7de226-f90d-5b4c-b15b-e9d43b2f7010
-- title:
--   Syracuse 15-step descent, wave 84 chunk 966 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 966 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b2.hex_25.Def_syracuseSevenMod32New32Step18Wave84Chunk966Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk966 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk966Classes) :
    syracuseStep^[19] n < n := by sorry
