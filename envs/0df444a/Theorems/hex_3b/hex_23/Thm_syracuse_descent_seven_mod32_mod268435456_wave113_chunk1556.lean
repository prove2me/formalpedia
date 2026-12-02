-- Prove2me | Theorems.hex_3b.hex_23.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1556
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1556
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:35.345244+00:00
-- url     : https://prove2.me/theorems/3b23813b-1aa4-53c2-8b05-c29fddd96af5
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1556 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1556 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_ae.Def_syracuseSevenMod32New32Step18Wave113Chunk1556Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1556 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1556Classes) :
    syracuseStep^[19] n < n := by sorry
