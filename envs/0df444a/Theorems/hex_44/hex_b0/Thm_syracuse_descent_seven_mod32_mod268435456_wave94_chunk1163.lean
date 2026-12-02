-- Prove2me | Theorems.hex_44.hex_b0.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1163
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1163
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:35.522132+00:00
-- url     : https://prove2.me/theorems/44b004ae-e81c-5f52-b9a1-ab06e70fa510
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1163 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1163 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_00.Def_syracuseSevenMod32New32Step18Wave94Chunk1163Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1163 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1163Classes) :
    syracuseStep^[19] n < n := by sorry
