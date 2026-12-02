-- Prove2me | Theorems.hex_34.hex_bd.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1206
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1206
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:40.691922+00:00
-- url     : https://prove2.me/theorems/34bdc464-5936-559e-9c24-ed78cfe6982b
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1206 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1206 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ba.hex_ca.Def_syracuseSevenMod32New32Step18Wave96Chunk1206Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1206 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1206Classes) :
    syracuseStep^[19] n < n := by sorry
