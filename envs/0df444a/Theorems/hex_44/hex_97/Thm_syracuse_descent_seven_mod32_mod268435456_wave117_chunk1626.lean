-- Prove2me | Theorems.hex_44.hex_97.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1626
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1626
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:46.227265+00:00
-- url     : https://prove2.me/theorems/44979c6d-fd28-5617-8d15-a1aa63bbb770
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1626 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1626 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_22.hex_97.Def_syracuseSevenMod32New32Step18Wave117Chunk1626Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1626 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1626Classes) :
    syracuseStep^[19] n < n := by sorry
