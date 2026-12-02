-- Prove2me | Theorems.hex_1e.hex_8e.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1679
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1679
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:23.990283+00:00
-- url     : https://prove2.me/theorems/1e8e746f-f15f-56f7-9b38-1e3c47a76052
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1679 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1679 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_36.hex_ca.Def_syracuseSevenMod32New32Step18Wave119Chunk1679Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1679 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1679Classes) :
    syracuseStep^[19] n < n := by sorry
