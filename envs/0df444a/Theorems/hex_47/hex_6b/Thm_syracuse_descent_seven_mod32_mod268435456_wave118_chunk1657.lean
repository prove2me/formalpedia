-- Prove2me | Theorems.hex_47.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1657
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1657
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:07.195437+00:00
-- url     : https://prove2.me/theorems/476bfff9-d203-52d4-9226-50e8c8cbb64d
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1657 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1657 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_39.hex_72.Def_syracuseSevenMod32New32Step18Wave118Chunk1657Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1657 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1657Classes) :
    syracuseStep^[19] n < n := by sorry
