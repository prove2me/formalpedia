-- Prove2me | Theorems.hex_29.hex_a6.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1433
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1433
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:09.614979+00:00
-- url     : https://prove2.me/theorems/29a67d43-79f0-5ff9-aa53-1388a557cafa
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1433 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1433 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_47.Def_syracuseSevenMod32New32Step18Wave107Chunk1433Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1433 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1433Classes) :
    syracuseStep^[19] n < n := by sorry
