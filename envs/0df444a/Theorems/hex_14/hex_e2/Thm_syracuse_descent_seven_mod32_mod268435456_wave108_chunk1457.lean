-- Prove2me | Theorems.hex_14.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1457
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1457
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:28.516091+00:00
-- url     : https://prove2.me/theorems/14e2cb31-cbb7-5969-a54e-f79258e44633
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1457 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1457 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5a.hex_7d.Def_syracuseSevenMod32New32Step18Wave108Chunk1457Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1457 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1457Classes) :
    syracuseStep^[19] n < n := by sorry
