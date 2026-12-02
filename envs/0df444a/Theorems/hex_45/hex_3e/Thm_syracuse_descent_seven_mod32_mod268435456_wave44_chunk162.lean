-- Prove2me | Theorems.hex_45.hex_3e.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk162
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk162
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:05.080155+00:00
-- url     : https://prove2.me/theorems/453ec378-2c6e-543d-b611-3f9999bcac82
-- title:
--   Syracuse 15-step descent, wave 44 chunk 162 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 162 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_fd.Def_syracuseSevenMod32New32Step18Wave44Chunk162Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk162 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk162Classes) :
    syracuseStep^[19] n < n := by sorry
