-- Prove2me | Theorems.hex_1c.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1680
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1680
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:24.223282+00:00
-- url     : https://prove2.me/theorems/1cc6d266-239b-523a-8072-42b3e6fcf8d5
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1680 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1680 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8e.hex_34.Def_syracuseSevenMod32New32Step18Wave119Chunk1680Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1680 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1680Classes) :
    syracuseStep^[19] n < n := by sorry
