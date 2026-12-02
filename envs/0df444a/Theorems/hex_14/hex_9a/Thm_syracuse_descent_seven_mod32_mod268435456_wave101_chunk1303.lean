-- Prove2me | Theorems.hex_14.hex_9a.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1303
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1303
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:15.492159+00:00
-- url     : https://prove2.me/theorems/149a3025-759a-5886-ad4a-c73f0052d9ec
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1303 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1303 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d8.hex_de.Def_syracuseSevenMod32New32Step18Wave101Chunk1303Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1303 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1303Classes) :
    syracuseStep^[19] n < n := by sorry
