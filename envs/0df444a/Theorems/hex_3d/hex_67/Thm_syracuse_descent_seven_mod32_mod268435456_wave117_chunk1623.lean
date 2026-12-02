-- Prove2me | Theorems.hex_3d.hex_67.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1623
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1623
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:46.730408+00:00
-- url     : https://prove2.me/theorems/3d67c1c1-ce41-566e-b156-ab714964654a
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1623 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1623 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_23.hex_7c.Def_syracuseSevenMod32New32Step18Wave117Chunk1623Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1623 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1623Classes) :
    syracuseStep^[19] n < n := by sorry
