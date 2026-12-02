-- Prove2me | Theorems.hex_37.hex_0a.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk891
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk891
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.914372+00:00
-- url     : https://prove2.me/theorems/370a455e-b850-58ab-90e5-e6be1492bacd
-- title:
--   Syracuse 15-step descent, wave 80 chunk 891 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 891 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_82.hex_00.Def_syracuseSevenMod32New32Step18Wave80Chunk891Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk891 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk891Classes) :
    syracuseStep^[19] n < n := by sorry
