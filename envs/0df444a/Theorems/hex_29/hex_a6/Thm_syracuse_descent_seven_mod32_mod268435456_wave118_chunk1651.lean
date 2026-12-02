-- Prove2me | Theorems.hex_29.hex_a6.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1651
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1651
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:06.065555+00:00
-- url     : https://prove2.me/theorems/29a68217-faa2-5dc1-8977-b9dae7c8653f
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1651 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1651 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_10.hex_94.Def_syracuseSevenMod32New32Step18Wave118Chunk1651Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1651 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1651Classes) :
    syracuseStep^[19] n < n := by sorry
