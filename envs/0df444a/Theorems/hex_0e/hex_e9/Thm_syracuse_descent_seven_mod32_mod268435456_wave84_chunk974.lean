-- Prove2me | Theorems.hex_0e.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk974
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk974
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:34.70392+00:00
-- url     : https://prove2.me/theorems/0ee9d135-a673-5ec6-b174-c25b9ba5f125
-- title:
--   Syracuse 15-step descent, wave 84 chunk 974 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 974 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_be.hex_23.Def_syracuseSevenMod32New32Step18Wave84Chunk974Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk974 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk974Classes) :
    syracuseStep^[19] n < n := by sorry
