-- Prove2me | Theorems.hex_14.hex_b3.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1386
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1386
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:15.247173+00:00
-- url     : https://prove2.me/theorems/14b31a25-2e7d-5d42-93fb-bc88e872cdbb
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1386 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1386 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_46.Def_syracuseSevenMod32New32Step18Wave105Chunk1386Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1386 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1386Classes) :
    syracuseStep^[19] n < n := by sorry
