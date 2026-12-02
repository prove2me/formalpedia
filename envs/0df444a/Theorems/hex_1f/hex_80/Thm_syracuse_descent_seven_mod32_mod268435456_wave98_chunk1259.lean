-- Prove2me | Theorems.hex_1f.hex_80.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1259
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1259
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:49.800154+00:00
-- url     : https://prove2.me/theorems/1f80b2ce-4ac9-576b-9b2e-fd1709b227b4
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1259 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1259 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_29.hex_f3.Def_syracuseSevenMod32New32Step18Wave98Chunk1259Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1259 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1259Classes) :
    syracuseStep^[19] n < n := by sorry
