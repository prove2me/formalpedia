-- Prove2me | Theorems.hex_1a.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1695
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1695
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:35.214736+00:00
-- url     : https://prove2.me/theorems/1af8ee9d-9c8d-599c-a709-3e826f65f648
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1695 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1695 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_39.hex_02.Def_syracuseSevenMod32New32Step18Wave120Chunk1695Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1695 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1695Classes) :
    syracuseStep^[19] n < n := by sorry
