-- Prove2me | Theorems.hex_29.hex_92.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1713
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1713
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:43.518942+00:00
-- url     : https://prove2.me/theorems/29928391-7269-5cee-b40e-cf45fcde5935
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1713 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1713 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c6.hex_8e.Def_syracuseSevenMod32New32Step18Wave121Chunk1713Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1713 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1713Classes) :
    syracuseStep^[19] n < n := by sorry
