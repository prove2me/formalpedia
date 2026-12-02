-- Prove2me | Theorems.hex_22.hex_c2.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk78
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk78
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:10.102962+00:00
-- url     : https://prove2.me/theorems/22c2e0fc-b8df-5af6-912d-e7776b51ae00
-- title:
--   Syracuse 15-step descent, wave 5 chunk 78 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 78 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ab.hex_b2.Def_syracuseSevenMod32New28Step14Wave5Chunk78Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk78 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk78Classes) :
    syracuseStep^[15] n < n := by sorry
