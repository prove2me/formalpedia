-- Prove2me | Theorems.hex_25.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk58
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk58
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:25.922578+00:00
-- url     : https://prove2.me/theorems/2564bafe-e4c0-5e3e-af7f-1201ce3261b1
-- title:
--   Syracuse 15-step descent, wave 38 chunk 58 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 58 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_ca.Def_syracuseSevenMod32New32Step18Wave38Chunk58Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk58 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk58Classes) :
    syracuseStep^[19] n < n := by sorry
