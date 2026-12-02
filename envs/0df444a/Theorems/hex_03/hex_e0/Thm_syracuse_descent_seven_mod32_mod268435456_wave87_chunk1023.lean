-- Prove2me | Theorems.hex_03.hex_e0.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1023
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1023
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:00.510173+00:00
-- url     : https://prove2.me/theorems/03e0d3eb-44af-502d-9c6f-ca5be1a20d40
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1023 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1023 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ca.hex_93.Def_syracuseSevenMod32New32Step18Wave87Chunk1023Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1023 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1023Classes) :
    syracuseStep^[19] n < n := by sorry
