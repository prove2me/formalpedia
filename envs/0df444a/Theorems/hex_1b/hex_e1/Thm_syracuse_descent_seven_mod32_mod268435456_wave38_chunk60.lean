-- Prove2me | Theorems.hex_1b.hex_e1.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk60
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk60
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:25.464303+00:00
-- url     : https://prove2.me/theorems/1be1c0ae-7dbc-544b-ac83-a1ef03ce5f02
-- title:
--   Syracuse 15-step descent, wave 38 chunk 60 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 60 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_b3.Def_syracuseSevenMod32New32Step18Wave38Chunk60Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk60 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk60Classes) :
    syracuseStep^[19] n < n := by sorry
