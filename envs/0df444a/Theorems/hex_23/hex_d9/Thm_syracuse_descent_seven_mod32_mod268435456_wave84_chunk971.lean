-- Prove2me | Theorems.hex_23.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk971
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk971
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:34.652561+00:00
-- url     : https://prove2.me/theorems/23d9322a-eb5f-5b4c-89f1-d0a15dc906e4
-- title:
--   Syracuse 15-step descent, wave 84 chunk 971 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 971 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ad.hex_da.Def_syracuseSevenMod32New32Step18Wave84Chunk971Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk971 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk971Classes) :
    syracuseStep^[19] n < n := by sorry
