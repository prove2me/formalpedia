-- Prove2me | Theorems.hex_1f.hex_2f.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1354
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1354
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:50.979301+00:00
-- url     : https://prove2.me/theorems/1f2fd38f-9516-5518-9744-6ef3bed056a7
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1354 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1354 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bc.hex_70.Def_syracuseSevenMod32New32Step18Wave103Chunk1354Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1354 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1354Classes) :
    syracuseStep^[19] n < n := by sorry
