-- Prove2me | Theorems.hex_2a.hex_13.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk845
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk845
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:13.388866+00:00
-- url     : https://prove2.me/theorems/2a135e2d-25c3-536f-8c7e-2f4aff3e9569
-- title:
--   Syracuse 15-step descent, wave 78 chunk 845 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 845 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d5.hex_c2.Def_syracuseSevenMod32New32Step18Wave78Chunk845Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk845 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk845Classes) :
    syracuseStep^[19] n < n := by sorry
