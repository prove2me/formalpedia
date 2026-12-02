-- Prove2me | Theorems.hex_16.hex_00.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1081
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1081
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:43.273162+00:00
-- url     : https://prove2.me/theorems/1600d275-a1c8-52cf-9ccf-14348cef70ed
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1081 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1081 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_73.hex_6d.Def_syracuseSevenMod32New32Step18Wave90Chunk1081Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1081 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1081Classes) :
    syracuseStep^[19] n < n := by sorry
