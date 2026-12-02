-- Prove2me | Theorems.hex_08.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk325
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk325
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:47.895202+00:00
-- url     : https://prove2.me/theorems/087a3c8a-6f13-5148-8451-f88d223a1840
-- title:
--   Syracuse 15-step descent, wave 52 chunk 325 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 325 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_f2.Def_syracuseSevenMod32New32Step18Wave52Chunk325Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk325 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk325Classes) :
    syracuseStep^[19] n < n := by sorry
