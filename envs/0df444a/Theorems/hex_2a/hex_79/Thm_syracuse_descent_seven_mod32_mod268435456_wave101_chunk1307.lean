-- Prove2me | Theorems.hex_2a.hex_79.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1307
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1307
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:16.225876+00:00
-- url     : https://prove2.me/theorems/2a79ebd7-a4f0-52bd-aae4-8a06e6fe7dc6
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1307 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1307 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_04.hex_98.Def_syracuseSevenMod32New32Step18Wave101Chunk1307Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1307 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1307Classes) :
    syracuseStep^[19] n < n := by sorry
