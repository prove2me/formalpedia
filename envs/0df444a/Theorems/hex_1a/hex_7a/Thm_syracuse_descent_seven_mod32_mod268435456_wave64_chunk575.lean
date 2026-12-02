-- Prove2me | Theorems.hex_1a.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk575
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk575
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:44.655856+00:00
-- url     : https://prove2.me/theorems/1a7a8088-bab4-5efd-bd39-7caa37e48406
-- title:
--   Syracuse 15-step descent, wave 64 chunk 575 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 575 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_94.Def_syracuseSevenMod32New32Step18Wave64Chunk575Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk575 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk575Classes) :
    syracuseStep^[19] n < n := by sorry
